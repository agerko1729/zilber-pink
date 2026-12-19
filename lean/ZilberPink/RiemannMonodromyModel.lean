import ZilberPink.RiemannArithmeticGalois

/-!
# The pointed kernel cover of a finite representation
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} {z : punctured P} {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H] (ρ : Completed z →* H)

def Realizes {n : ℕ} (M : Model P n) (u : M.layer z) : Prop :=
  ∀ a b, M.turn z a u = M.turn z b u ↔ ρ a = ρ b

theorem exists_monodromy_model (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hc : Continuous ρ) :
    ∃ (n : ℕ) (M : Model P n) (u : M.layer z), M.IsArithmetic ∧ M.HasConjugates ∧
      PathConnectedSpace M.Ω ∧ Realizes ρ M u := by
  have h : Presentations P (fun M => M.IsArithmetic ∧ M.HasConjugates) := by
    intro _ _ _ _ _ S
    exact S.exists_arithmetic_coordinates hP
  let f := ρ.comp (Trace.eta _)
  haveI := Subgroup.finiteIndex_ker f
  let N := FiniteIndexNormalSubgroup.ofSubgroup f.ker
  obtain ⟨n,M,u,⟨h₁,h₂⟩,hp,he⟩ := h.realize z N
  have ht (t : Completed z) : ∃ w, M.permutes z w u = M.turn z t u ∧ f w = ρ t := by
    have hu := (M.continuous_turn z u).continuousAt.eventually ((isOpen_discrete {M.turn z t u}).eventually_mem rfl)
    have hv := hc.continuousAt.eventually ((isOpen_discrete {ρ t}).eventually_mem rfl)
    obtain ⟨_,⟨hd,hr⟩,⟨w,rfl⟩⟩ := mem_closure_iff_nhds.mp (Trace.dense_eta (Loops z) t) _ (hu.and hv)
    change M.turn z (Trace.eta _ w) u = M.turn z t u at hd
    rw [M.turn_eta] at hd
    exact ⟨w,hd,hr⟩
  refine ⟨n,M,u,h₁,h₂,hp,fun a b => ?_⟩
  obtain ⟨w,hw,hwa⟩ := ht a
  obtain ⟨v,hv,hvb⟩ := ht b
  rw [← hw,← hv,← hwa,← hvb,he]
  change (w : Loops z ⧸ f.ker) = v ↔ f w = f v
  rw [QuotientGroup.eq,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]

end
end ZilberPink.RiemannCover
