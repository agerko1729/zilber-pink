import ZilberPink.SectionRatiosBlocks
import ZilberPink.PeriodSectionJetsBetti

/-!
# The joint space of section jets in copies of the sampled fiber
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates OrbitDescent AffineLine PlaneVariation
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P S : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} (W : Variation (model P) r)

abbrev SampleCopies (S : Finset ℂ) (r : ℕ) := (Bool × Fin r) × (Fin r × ↥S)

def regroup (S : Finset ℂ) (r : ℕ) : (Index S r → ℂ) →ₗ[ℂ] (SampleCopies S r → ℂ) where
  toFun v i := v (i.2.2,i.1.1,i.2.1,i.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regroup_algebraic (U : Submodule ℂ (Index S r → ℂ)) :
    AlgebraicSpace (U.map (regroup S r)) ↔ AlgebraicSpace U := by
  rw [algebraicSpace_iff,algebraicSpace_iff]
  constructor
  · intro h σ v hv
    obtain ⟨w,hw,he⟩ := h σ _ ⟨v,hv,rfl⟩
    have ht : w = σ ∘ v := by
      funext ⟨z,b,j,k⟩
      exact congrFun he ((b,k),j,z)
    rwa [← ht]
  rintro h σ _ ⟨v,hv,rfl⟩
  exact ⟨_,h σ v hv,rfl⟩

def coordinates (t : ℂ) : Mat r := (W.H (line P t) (line P t))⁻¹

theorem coordinates_det (t : ℂ) : (coordinates W t).det ≠ 0 :=
  ((W.H (line P t) (line P t)).isUnit_nonsing_inv_det
    (isUnit_iff_ne_zero.mpr (W.polarized _ _ (W.covers _)).basis)).ne_zero

theorem coordinates_step (t : ℂ) (p : ℤ) (v : Vec r) :
    (coordinates W t).mulVec v ∈ step W.label 1 p ↔ v ∈ step W.label (W.H (line P t) (line P t)) p := by
  rw [coordinate_step,mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (W.polarized _ _ (W.covers _)).basis)]
  simp only [not_le,coordinates]

def sampledSpace (S : Finset ℂ) (a : Fin r → ℤ) : Submodule ℂ (SampleCopies S r → ℂ) :=
  (bettiSpace W (line_curve P) S a (coordinates W)).map (regroup S r)

theorem sampledSpace_map {B : ↥S → Mat r} {T : ℂ → Mat r}
    (he : ∀ t : ↥S, T t.val = B t * coordinates W t.val) :
    (sampledSpace W S a).map (copyAction _ (blockDiagonal B)) =
      (bettiSpace W (line_curve P) S a T).map (regroup S r) := by
  have hk (F : ℂ → Mat r) : copyAction _ (blockDiagonal B)
      (regroup S r (betti S W (line P) (coordinates W) F)) =
      regroup S r (betti S W (line P) T F) := by
    funext ⟨⟨b,k⟩,j,t⟩
    rw [block_copy]
    let C := if b then deriv (W.localBasis (line P) F t.val) t.val else F t.val
    change (B t * (coordinates W t.val * C)) j k = (T t.val * C) j k
    rw [he,← mul_assoc]
  unfold sampledSpace bettiSpace
  simp only [Submodule.map_span,Set.image_image,hk]

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
