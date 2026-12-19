import ZilberPink.InertiaConjugate
import ZilberPink.InertiaFixed
import ZilberPink.InertiaModel
import ZilberPink.RiemannArithmeticGalois
import ZilberPink.RiemannConjugateAny

/-!
# Comparing the finite actions of substituted meridians
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover Trace

variable {P : Finset ℂ} {n : ℕ} {z : punctured P} {b : Place} (σ : baseAut z)

private theorem compare_branch {M N : Model P n} (h : M.Conjugate σ.val N)
    (i : Fin n) (hi : Injective (fun j => N.F.v (N.S.list z j) i)) :
    HasBranch M b ↔ HasBranch N (b.conjugate σ.val) := by
  have hz := σ.property.1
  have hz' : σ.val.symm z.val = z.val := (σ.val.symm_apply_eq).mpr hz.symm
  have hm (x) : N.F.v (h.map x) i = σ.val (M.F.v x i) := congrFun (h.pos x) i.succ
  have hn (x) : M.F.v (h.symm.map x) i = σ.val.symm (N.F.v x i) := congrFun (h.symm.pos x) i.succ
  have hj : Injective (fun j => M.F.v (M.S.list z j) i) :=
    transport_separates h.symm (f := fun x => N.F.v x i) (g := fun x => M.F.v x i) hn hz'.symm hi
  constructor
  · exact transfer_branch h (M.F.controlled i) (N.F.controlled i) hm hz.symm hj
  intro hx
  have he := transfer_branch h.symm (N.F.controlled i) (M.F.controlled i) hn hz'.symm hi hx
  rwa [show (b.conjugate σ.val).conjugate σ.val.symm = b by cases b <;> simp [Place.conjugate]] at he

variable {a d : Loops z} {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]

theorem fixed_points (ha : Meridian b a) (hd : Meridian (b.conjugate σ.val) d)
    (ρ : Completed z →* H) (hρ : Continuous ρ) (L : Type) [Finite L] [MulAction H L] :
    (∃ u : L, ρ (profiniteAction z σ (eta _ a)) • u = u) ↔ ∃ v : L, ρ (eta _ d) • v = v := by
  obtain ⟨n,N,i,hi,hN⟩ := Action.realize L ρ hρ
  obtain ⟨M,h⟩ := N.conjugate_exists σ.val.symm (σ⁻¹).property.2
  have e : M.Conjugate σ.val N := h.symm
  have he := matches_profiniteAction z σ (eta _ a) n M N e
  rw [← hN,← hN,N.turn_eta,← branch_iff_fixed N hd,← compare_branch σ e i hi,
    branch_iff_fixed M ha,← M.turn_eta]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := e.lift_surjective σ.property.1 u
    exact ⟨v,e.lift_injective σ.property.1 ((he v).trans hu)⟩
  rintro ⟨v,hv⟩
  exact ⟨_,(he v).symm.trans (congrArg (e.lift σ.property.1) hv)⟩


end
end ZilberPink.RiemannCover.Inertia
