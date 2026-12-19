import ZilberPink.LoopProjectionThird
import ZilberPink.DominantPresentations

/-!
# Separating alteration of the base from the congruence covering
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

/-- A geometric presentation independent of the variation and of its monodromy. -/
def DominantCrossings : Prop := ∀ B : ModelObj, ∃ (A : ModelObj) (g : A.X → B.X),
    A.M.RegularInCharts B.M g ∧ DenseRange g ∧ A.M.HasCrossingCover

theorem DominantCrossings.presentations_of_affine (hc : DominantCrossings) (h : AffineLoopRealization) :
    DominantPresentations := by
  intro C r V
  obtain ⟨B,f,hf,hd,hfree⟩ := Variation.exists_free_of_affine h C.smooth V
  obtain ⟨A,g,hg,hd',ha⟩ := hc B
  let t := Classical.arbitrary A.X
  refine ⟨A,f ∘ g,hf.comp hg,t,hd.comp hd' hf.continuous,ha,?_⟩
  rintro _ ⟨γ,rfl⟩ he
  have ht : (V.pullback (hf.comp hg)).transportChange γ = (V.pullback hf).transportChange (hg.onPath γ) := by
    rw [V.pullback_transportChange,V.pullback_transportChange]
    rfl
  rw [ht] at he ⊢
  exact hfree (g t) _ ⟨hg.onPath γ,rfl⟩ he
end
end ZilberPink.Coordinates
