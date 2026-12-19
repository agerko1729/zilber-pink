import ZilberPink.InertiaAction
import ZilberPink.AAICompletion

/-!
# Testing fixed points in completed finite actions by one covering
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover

namespace Action

variable {P : Finset ℂ} {z : punctured P} {H : Type} [Group H] [TopologicalSpace H]
  [DiscreteTopology H] (L : Type) [MulAction H L] [Finite L]

theorem realize (ρ : Completed z →* H) (hρ : Continuous ρ) :
    ∃ (n : ℕ) (M : Model P n) (i : Fin n), Injective (fun j => M.F.v (M.S.list z j) i) ∧
      ∀ a : Completed z, (∃ u, M.turn z a u = u) ↔ ∃ v : L, ρ a • v = v := by
  letI := pathConnected_punctured P
  let τ := ρ.comp (Trace.eta (Loops z))
  let D := cover (L := L) τ
  have hf : ((Energy.Characters.Sheets.Total.proj : D.Total → punctured P) ⁻¹' {z}).Finite := by
    refine (finite_range (fun u : L => (⟨z,u⟩ : D.Total))).subset ?_
    rintro ⟨x,u⟩ (rfl : x = z)
    exact ⟨u,rfl⟩
  obtain ⟨S⟩ := exists_sheets D.covering z hf
  obtain ⟨n,F,hF⟩ := S.exists_distinct_coordinates S.separators
  let M := Model.of F
  obtain ⟨i,hi⟩ := hF z
  refine ⟨n,M,i,hi,?_⟩
  let k := τ (.fromPath (NormalCover.start z z))
  let m : L → M.layer z := fun v => ⟨label τ (k⁻¹ • v),rfl⟩
  have hm (v) : (m v).val = (⟨z,k⁻¹ • v⟩ : D.Total) := label_eq τ _
  have hin : Injective m := by
    intro u v h
    have hh := congrArg Subtype.val h
    rw [hm,hm] at hh
    exact (MulAction.toPerm k⁻¹).injective (congrArg (fun x : D.Total => x.label) hh)
  have hsur : Surjective m := by
    rintro ⟨⟨x,v⟩,(rfl : x = z)⟩
    exact ⟨k • v,Subtype.ext ((hm _).trans (by rw [inv_smul_smul]))⟩
  have he (a : Completed z) (v : L) : M.turn z a (m v) = m (ρ a • v) := by
    refine Trace.completed_ext (M.continuous_turn z (m v))
      ((continuous_of_discreteTopology (f := fun h : H => m (h • v))).comp hρ) ?_ a
    intro w
    change M.turn z (Trace.eta _ w) (m v) = m (τ w • v)
    rw [Model.turn_eta]
    apply Subtype.ext
    change (D.covering.monodromy w.toPath ⟨label τ (k⁻¹ • v),rfl⟩).val = label τ (k⁻¹ • (τ w • v))
    rw [endpoint]
    change label τ ((k⁻¹ * τ w * k) • (k⁻¹ • v)) = _
    rw [mul_smul,mul_smul,smul_inv_smul]
  intro a
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := hsur u
    exact ⟨v,hin ((he _ _).symm.trans hu)⟩
  rintro ⟨v,hv⟩
  exact ⟨m v,by rw [he,hv]⟩

end Action

end
end ZilberPink.RiemannCover.Inertia
