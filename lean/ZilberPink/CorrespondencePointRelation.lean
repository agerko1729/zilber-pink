import ZilberPink.CorrespondencePointFrames
import ZilberPink.CorrespondencePointFilter
import ZilberPink.FFAxes
import ZilberPink.LieIdeal
import ZilberPink.LieInclusion

/-!
# The joint Lie algebra when the two period projections have equal rank
-/

namespace ZilberPink.Legendre.Coupled

open Coordinates HodgeSum UpperCharts
noncomputable section

def coordinated (J : Submodule ℂ (Mat (2+2))) (S R T U : Mat 2) : Prop :=
  block (rot S T) (rot R U) ∈ J

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A B : UpperCharts M) (x : X)

theorem relations (hr : (A.variation.directSum B.variation rfl).pointOrbitRank x ≤
      A.variation.pointOrbitRank x) (hb : B.variation.pointOrbitRank x ≠ 0) :
    Relations (coordinated ((A.variation.directSum B.variation rfl).pointLieSpace x)
      (splitting (A.value x x)) (splitting (B.value x x))) := by
  let W := A.variation.directSum B.variation rfl
  let J := W.pointLieSpace x
  let S := splitting (A.value x x)
  let R := splitting (B.value x x)
  have hS : S.det ≠ 0 := (polarized (A.pos x x (A.covers x))).basis
  have hR : R.det ≠ 0 := (polarized (B.pos x x (B.covers x))).basis
  have hW := (W.polarized x x (W.covers x)).basis
  let L := projLeft 2 2
  let H := projRight 2 2
  change Relations (coordinated J S R)
  constructor
  · unfold coordinated
    rw [← pair_grade hS hR]
    exact grade_mem_lie W.weight W.label (W.H x x) hW
  · intro T U T' U' ht hu c
    have he := (Transvection.blocks 2 2).map_smul c (rot S T',rot R U')
    change block (c • rot S T') (c • rot R U') = c • block (rot S T') (rot R U') at he
    unfold coordinated
    rw [map_sub,map_sub,map_smul,map_smul,← block_sub,he]
    exact J.sub_mem ht (J.smul_mem c hu)
  · intro T U T' U' ht hu
    unfold coordinated br
    rw [map_sub,map_sub,rot_mul hS,rot_mul hS,rot_mul hR,rot_mul hR,← block_sub,← block_mul,← block_mul]
    exact (rational_pointGroup W.weight W.label (W.H x x) hW).commutator_mem_lie ht hu
  · intro T U ht hz
    have hp : W.ChartQuotient A.variation x x L x :=
      ⟨W.covers x,A.covers x,A.variation.directSum_compatible_left B.variation rfl (W.covers x)⟩
    obtain ⟨_,_,he,hs⟩ := hp.projection rfl
    have hu : L.l (block (rot S T) (rot R U)) ∈ parabolicSpace label S := by
      rw [L.l_eq (project_left _ _),lower_iff hS,unrot_rot hS]
      exact hz
    have hm := hs.reflect_of_rank_le (by rw [he]; exact hr) ht hu
    have hd := ((block_mem_parabolic label label S _ R _).mp hm).2
    simpa only [unrot_rot hR] using (lower_iff hR _).mp hd
  · have hp : W.ChartQuotient B.variation x x H x :=
      ⟨W.covers x,B.covers x,A.variation.directSum_compatible_right B.variation rfl (W.covers x)⟩
    obtain ⟨_,_,he,_⟩ := hp.projection rfl
    have hn : ¬ J.map H.l ≤ parabolicSpace label R := by
      rw [show J.map H.l = B.variation.pointLieSpace x from he]
      exact fun h => hb (Filtered.rank_eq_zero_of_le h)
    obtain ⟨U,⟨T,ht,rfl⟩,hu⟩ := SetLike.not_le_iff_exists.mp hn
    refine ⟨unrot S (L.l T),unrot R (H.l T),?_,mt (lower_iff hR _).mpr hu⟩
    unfold coordinated
    rw [rot_unrot hS,rot_unrot hR,← A.variation.directSum_lie_block B.variation rfl x ht]
    exact ht

end
end ZilberPink.Legendre.Coupled
