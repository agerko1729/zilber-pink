import ZilberPink.ABQShift
import ZilberPink.ABGPacket

/-!
# Recovering the source lower bound on a shifted lattice

Inputs are the size rule on the original lattice, grading
with zero bottom loss, and a cardinality bound on the top
loss. The index term in the resulting lower bound is the
actual logarithmic index of the orbit enlargement.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

def flagSize (q : ℕ) (endpoint logVolume active dormant length : ℝ) : ℝ :=
  2*(endpoint*q - logVolume + length*active + (1-length)*dormant)

private theorem flagSize_lower {q : ℕ} {B V W H L D : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1)
    (hD : 0 ≤ D) (hV : V ≤ D) (hH : -D ≤ H) :
    2*B*q - 4*D + 2*L*W ≤ flagSize q B V W H L := by
  have he := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hL')
  unfold flagSize
  linarith only [he,hV,mul_nonneg hL hD]

private theorem flagSize_upper {B L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    flagSize 1 B (-D) 0 D L ≤ 2*B + 4*D := by
  unfold flagSize
  rw [Nat.cast_one]
  linarith only [mul_nonneg hL hD]

variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

local notation "q" => finrank R E
variable {b c : ℕ} {j : Fin b → ℕ} (M : A.WireMeasurements c j)

/-- All measurements are normalized per copy and by the logarithm of k.
The grading inequality assumes the bottom piece has zero size. -/
structure OriginalBounds (k : ℝ) (s d w : ℕ) (C length : ℝ) where
  endpoint : ℝ
  logVolume : ℝ
  dormant : ℝ
  volume_le : logVolume ≤ C*d*q
  dormant_ge : -(C*d*q) ≤ dormant
  original : ℝ
  top : ℝ
  source_rule : flagSize q (endpoint + digits k s) logVolume w dormant length ≤ original
  grade_cold : original ≤ M.source + top
  top_le : top ≤ 2 * (Real.log (A.topOrder s) / Real.log k)
  target_rule : ∀ i, M.target i ≤ flagSize 1 endpoint (-(C*d)) 0 (C*d) length

variable [Module.Free R E] [Module.Finite R E] {A M} {s d w : ℕ} {k C length : ℝ}

def OriginalBounds.sizeBounds (B : A.OriginalBounds M k s d w C length) (hA : A.Separates)
    (hs : A.Clears s) (hk : 1 < k) (hc : 0 ≤ C) (hl : 0 ≤ length) (hl' : length ≤ 1) :
    SizeBounds M d w C length where
  endpoint := B.endpoint
  shift := digits k s
  indexTerm := Real.log A.index / Real.log k
  nonneg := A.log_index_nonneg hA hk
  lower := by
    have h := flagSize_lower («q» := q) (B := B.endpoint + digits k s) (W := (w:ℝ))
      hl hl' (by positivity) B.volume_le B.dormant_ge
    have ht := B.top_le
    rw [A.log_topOrder hA hs] at ht
    linarith only [h,B.source_rule,B.grade_cold,ht]
  upper := by
    intro i
    have he := (B.target_rule i).trans (flagSize_upper hl (by positivity))
    linarith only [he]

theorem OriginalBounds.weight_add_log_index (B : A.OriginalBounds M k s d w C length)
    (hA : A.Separates) (hs : A.Clears s) (hk : 1 < k) (hc : 0 ≤ C) (hl : 0 ≤ length) (hl' : length ≤ 1)
    {S : A.Translates} {m : ℕ} (hp : S.Packets M m) :
    length*w + Real.log A.index / Real.log k ≤ 4*C*d*q :=
  hp.weight_add_index (B.sizeBounds hA hs hk hc hl hl')

end Action

end
end ZilberPink.DyadicOrbit
