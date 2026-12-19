import ZilberPink.AATPairing
import ZilberPink.PointBasisHeight

/-!
# Hodge basis bounds preserved under integral isometries
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r}

/-- Use the same fixed tensor formats and integral spanning requirement
as in the marked basis height. Only the norm on basis vectors changes. -/
def LengthBound (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (H : ℕ) : Prop :=
  let t := basisFormats r (MatrixWords.characterDegree w a)
  2 ≤ H ∧ ∀ j ≤ t.2, ∀ p, PairBound Q (hodgeVectors w a B t.1 j p) H

theorem LengthBound.of_group_eq {H : ℕ} (h : LengthBound w a Q B H) (hB : Polarized w a Q B)
    (hD : Polarized w a Q D) (he : pointGroup w a B = pointGroup w a D) :
    LengthBound w a Q D H := by
  refine ⟨h.1,fun j hj p => ?_⟩
  rw [← hodgeVectors_eq_of_pointGroup_eq hB hD he]
  exact h.2 j hj p

theorem LengthBound.transport {H : ℕ} (h : LengthBound w a Q B H) (e : RationalChange r) (he : e.integral)
    (hp : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    LengthBound w a P (e.l * B) H := by
  refine ⟨h.1,fun j hj p => ?_⟩
  rw [← image_hodgeVectors e he]
  exact (h.2 j hj p).image e hp

theorem lengthBound_transport_iff (e : RationalChange r) (he : e.integral)
    (hp : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) (H : ℕ) :
    LengthBound w a P (e.l * B) H ↔ LengthBound w a Q B H := by
  refine ⟨fun h => ?_,fun h => h.transport e he hp⟩
  have hv (v u) : pairing Q (e.v.mulVec v) (e.v.mulVec u) = pairing P v u := by
    rw [← hp,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec,Matrix.one_mulVec]
  have ht := h.transport e.reverse ⟨he.2,he.1⟩ hv
  change LengthBound w a Q (e.v * (e.l * B)) H at ht
  rwa [← mul_assoc,e.vl,one_mul] at ht

theorem lengthBound_of_pointBasisHeight (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ B, LengthBound w a Q B (C * pointBasisHeight w a B) := by
  let t := basisFormats r (MatrixWords.characterDegree w a)
  choose c hc hb using fun j => pairBound_of_basisBound Q t.1 j
  let C := (Finset.range (t.2 + 1)).sup c
  have hle (j) (hj : j ≤ t.2) : c j ≤ C := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hC := (hc 0).trans (hle 0 (Nat.zero_le _))
  refine ⟨C,hC,fun B => ?_⟩
  have hB := basisHeight_spec w a B t.1 t.2
  refine ⟨hB.1.trans (le_mul_of_one_le_left' hC),fun j hj p => ?_⟩
  exact (hb j _ _ (hB.2 j hj p)).mono (Nat.mul_le_mul_right _ (hle j hj))

end ZilberPink.Coordinates.Tensor
