import ZilberPink.SectionRatiosBlocks
import ZilberPink.PeriodSectionJetsBetti
import ZilberPink.GaugeCorrectionSections

/-!
# A scalar ratio criterion for arithmetic descent on the line

The common ambient space is the direct sum of the
filtered fibers at the nodes, written in their given
splitting bases. The diagram consists of coordinate
filtration steps supported on individual nodes and
the joint space of first jets of twisted sections.
-/

/-!
## The joint space of section jets in copies of the sampled fiber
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

/-! ## Descent from scalar ratios -/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates OrbitDescent AffineLine PlaneVariation
noncomputable section

variable {P S : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} (W : Variation (model P) r)

def SampleRatios (S : Finset ℂ) (a : Fin r → ℤ) : Prop :=
  PluckerRatios (diagram (excluded W.label) (sampledSpace W S a))

theorem ratios_iff_vector : SampleRatios W S a ↔ BettiVector W S a := by
  rw [SampleRatios,block_ratios_iff _ _ (fun i => (true,i))]
  constructor
  · rintro ⟨B,hB,ha⟩
    let T := fun t => if h : t ∈ S then B ⟨t,h⟩ * coordinates W t else 1
    have he (t : ↥S) : T t.val = B t * coordinates W t.val := dif_pos t.property
    refine ⟨T,fun t ht => ?_,by rwa [sampledSpace_map W he,regroup_algebraic] at ha⟩
    obtain ⟨hd,hu⟩ := hB ⟨t,ht⟩
    rw [he ⟨t,ht⟩,det_mul]
    refine ⟨mul_ne_zero hd (coordinates_det W t),fun p v => ?_⟩
    rw [← mulVec_mulVec,← coordinates_step W t]
    refine ⟨fun hv => ?_,fun hv => (upper_iff _).mp hu p hv⟩
    have hk := (upper_iff _).mp (LineJet.upper_inverse hd hu) p hv
    rwa [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec] at hk
  rintro ⟨T,hT,ha⟩
  let B := fun t : ↥S => T t.val * (coordinates W t.val)⁻¹
  have he (t : ↥S) : T t.val = B t * coordinates W t.val := by
    rw [show B t = T t.val * (coordinates W t.val)⁻¹ from rfl,mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (coordinates_det W t.val)),mul_one]
  refine ⟨B,fun t => ?_,by rwa [sampledSpace_map W he,regroup_algebraic]⟩
  obtain ⟨hd,hu⟩ := hT _ t.property
  rw [he,det_mul] at hd
  refine ⟨left_ne_zero_of_mul hd,(upper_iff _).mpr ?_⟩
  intro p v hv
  rw [show B t = T t.val * (coordinates W t.val)⁻¹ from rfl,← mulVec_mulVec,hu,← coordinates_step,
    mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (coordinates_det W t.val)),one_mulVec]
  exact hv

variable {V : Variation (model P) r} {z : Space P}

theorem arithmetic_iff_sampleRatios (D : V.MonodromySplit (smooth P) z)
    (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔
      SampleRatios D.moving.variation (sample P D.s) F.degree :=
  (arithmetic_iff_vector_sample D F hp).trans (ratios_iff_vector _).symm

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
