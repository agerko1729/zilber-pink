import ZilberPink.SectionRatiosJets
import ZilberPink.GaugeCorrectionSections

/-!
# A scalar ratio criterion for arithmetic descent on the line

The common ambient space is the direct sum of the
filtered fibers at the nodes, written in their given
splitting bases. The diagram consists of coordinate
filtration steps supported on individual nodes and
the joint space of first jets of twisted sections.
-/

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
