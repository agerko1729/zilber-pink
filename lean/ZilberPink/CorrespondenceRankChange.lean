import ZilberPink.CorrespondenceRankMatch
import ZilberPink.CorrespondenceRankGerm
import ZilberPink.IntegralChange

/-!
# Changing the two integral markings of a complex period relation
-/

namespace ZilberPink.Legendre

open Coordinates
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {i j x : X}

private theorem change_near (A : UpperCharts M) (hi : x ∈ A.variation.patch i) (hj : x ∈ A.variation.patch j) :
    M.Near x (fun y => Matches (A.variation.transition hi hj).l (A.value j y) (A.value i y)) := by
  apply ((A.openPatch i x hi).and ((A.openPatch j x hj).and (A.locallyConstant i j x hi hj))).mono
  rintro y ⟨hy,hz,he⟩
  have hm := A.mobius i j y hy hz
  rw [he] at hm
  exact hm

theorem matchGerm_change {A B : UpperCharts M} {T U : Mat 2}
    (hi : x ∈ A.variation.patch i) (hj : x ∈ B.variation.patch i)
    (he : (B.variation.transition hj (B.variation.covers x)).l * U =
      T * (A.variation.transition hi (A.variation.covers x)).l) :
    MatchGerm A B U x x ↔ MatchGerm A B T i x := by
  let V := A.variation.transition hi (A.variation.covers x)
  let W := B.variation.transition hj (B.variation.covers x)
  change W.l * U = T * V.l at he
  have hp := (change_near A hi (A.variation.covers x)).and (change_near B hj (B.variation.covers x))
  unfold MatchGerm
  constructor
  · intro h
    apply (hp.and h).mono
    rintro y ⟨⟨hv,hw⟩,hu⟩
    have h' := (hw.compose hu).compose hv.inverse
    change Matches (W.l * U * V.l⁻¹) _ _ at h'
    rwa [he,Matrix.inv_eq_right_inv V.lv,mul_assoc,V.lv,mul_one] at h'
  intro h
  apply (hp.and h).mono
  rintro y ⟨⟨hv,hw⟩,ht⟩
  have h' := hw.inverse.compose (ht.compose hv)
  change Matches (W.l⁻¹ * (T * V.l)) _ _ at h'
  rwa [← he,Matrix.inv_eq_right_inv W.lv,← mul_assoc,W.vl,one_mul] at h'

end
end ZilberPink.Legendre
