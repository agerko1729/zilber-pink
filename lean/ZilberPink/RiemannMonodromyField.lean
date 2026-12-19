import ZilberPink.RiemannFieldModel
import ZilberPink.RiemannMonodromyModel

/-!
# Exact field of definition for a pointed kernel cover
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} {z : punctured P} {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H] (ρ : Completed z →* H)

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val) (E : IntermediateField ℚ Kbar)

def KernelStable : Prop :=
  ∀ g : galoisGroup z, g.val ∈ E.fixingSubgroup → ∀ a,
    ρ (galoisAction hP hz g a) = 1 ↔ ρ a = 1

omit [Finite H] [TopologicalSpace H] [DiscreteTopology H] in
theorem Realizes.fixed_iff {n : ℕ} {M : Model P n} {u : M.layer z} (h : Realizes ρ M u)
    (a : Completed z) : M.turn z a u = u ↔ ρ a = 1 := by
  simpa using h a 1

/-- The field controls equations over the punctured line and all the marked coordinates. -/
theorem exists_monodromy_over (he : E.fixingSubgroup ≤ galoisGroup z)
    (hc : Continuous ρ) (hs : KernelStable ρ hP hz E) :
    ∃ (d : ℕ) (N : Model P d) (v : N.layer z), PathConnectedSpace N.Ω ∧
      Realizes ρ N v ∧ Model.Defined E v ∧
      ∀ σ : baseAut z, σ.val ∈ fixingLifts z E → Model.PointedFixed v σ := by
  obtain ⟨n,M,u,h₁,h₂,hp,h⟩ := exists_monodromy_model ρ hP hc
  haveI := hp
  obtain ⟨d,F,hF⟩ := Model.exists_pointed h₁ h₂ u hz
  let N := Model.of F
  let v : N.layer z := u
  have hf (σ : baseAut z) (hσ : σ.val ∈ fixingLifts z E) : Model.PointedFixed v σ := by
    obtain ⟨_,g,hg,hg'⟩ := hσ
    let k : galoisGroup z := ⟨g,he hg⟩
    apply (hF σ).mpr
    intro a
    rw [← galoisAction_eq hP hz k σ hg',h.fixed_iff,h.fixed_iff]
    exact hs k hg a
  haveI : PathConnectedSpace N.Ω := hp
  exact ⟨d,N,v,hp,h,Model.defined_of_pointed E v hP hz he hf,hf⟩

end
end ZilberPink.RiemannCover
