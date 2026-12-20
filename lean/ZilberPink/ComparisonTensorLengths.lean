import ZilberPink.ComparisonLatticeBases
import ZilberPink.AATHeight

/-!
# Recovering invariant lengths in each tensor format

A coordinate bound in one reference polarization gives a
length bound in any other integral isometric marking.
-/

namespace ZilberPink.Coordinates

open Set Tensor IntegralImages
noncomputable section

variable {r : ℕ}

namespace Tensor

variable {Q R : Matrix (Fin r) (Fin r) ℚ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {m k H : ℕ}

def FormatLengths (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (m k H : ℕ) : Prop :=
  2 ≤ H ∧ ∀ j ≤ k, ∀ p, PairBound Q (hodgeVectors w a B m j p) H

theorem FormatLengths.mono (h : FormatLengths w a Q B m k H) {K : ℕ} (he : H ≤ K) :
    FormatLengths w a Q B m k K :=
  ⟨h.1.trans he,fun j hj p => (h.2 j hj p).mono he⟩

theorem FormatLengths.transport (h : FormatLengths w a Q B m k H) (e : RationalChange r) (he : e.integral)
    (hp : ∀ v u, pairing R (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    FormatLengths w a R (e.l*B) m k H := by
  refine ⟨h.1,fun j hj p => ?_⟩
  rw [← image_hodgeVectors e he]
  exact (h.2 j hj p).image e hp

theorem FormatLengths.unmark (e : RationalChange r) (he : e.integral)
    (hp : ∀ v u, pairing R (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (h : FormatLengths w a R (e.l*B) m k H) : FormatLengths w a Q B m k H := by
  have hv (v u) : pairing Q (e.v.mulVec v) (e.v.mulVec u) = pairing R v u := by
    rw [← hp,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec,Matrix.one_mulVec]
  have ht := h.transport e.reverse ⟨he.2,he.1⟩ hv
  change FormatLengths w a Q (e.v*(e.l*B)) m k H at ht
  rwa [← mul_assoc,e.vl,one_mul] at ht

theorem formatLengths_of_basis (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ d : ℕ, ∀ {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {H : ℕ},
      HodgeBasisBound w a B m k H → FormatLengths w a Q B m k (d*H) := by
  choose c hc hb using fun j => pairBound_of_basisBound Q m j
  let d := (Finset.range (k+1)).sup c
  have hle (j) (hj : j ≤ k) : c j ≤ d := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hd := (hc 0).trans (hle 0 (Nat.zero_le _))
  exact ⟨d,fun {w a B H} h => ⟨h.1.trans (le_mul_of_one_le_left' hd),fun j hj p =>
    (hb j _ _ (h.2 j hj p)).mono (Nat.mul_le_mul_right _ (hle j hj))⟩⟩

end Tensor

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem formatLengths_of_marked (Q : Matrix (Fin r) (Fin r) ℚ) (N : ℕ → ℕ → ℕ) (m k : ℕ) :
    ∃ d : ℕ, ∀ {x : X} {b : ℕ}, 2 ≤ b → V.MarkedBasisBound Q x (fun i j => b^N i j) →
      FormatLengths V.weight V.label (V.Q x) (V.H x x) m k (b^d) := by
  obtain ⟨d,hd⟩ := formatLengths_of_basis Q m k
  refine ⟨d+N m k,?_⟩
  rintro x b hb ⟨e,he,hQ,_,h⟩
  exact ((hd (h m k)).unmark e he hQ).mono (mul_pow_le hb _ _)

end Variation
end
end ZilberPink.Coordinates
