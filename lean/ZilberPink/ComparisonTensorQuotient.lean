import ZilberPink.ComparisonTensorVectors
import ZilberPink.ComparisonTensorSection
import ZilberPink.ComparisonTensorMetric
import ZilberPink.AATFormats

/-!
# Integral Hodge spans of a quotient

The projection needs one controlled denominator in a given
format. A rational section is used only to show spanning,
so its denominator need not enter the estimate.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Set Matrix Tensor Tensor.Rectangular
noncomputable section

variable {r s : ℕ} (P : MTQuotient r s) (Q : Matrix (Fin r) (Fin r) ℚ) (R : Matrix (Fin s) (Fin s) ℚ)

theorem uniform_pair_quotient (m k : ℕ) :
    ∃ d : ℕ, ∀ {w p : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s} {H : ℕ},
      Polarized w a Q B → Polarized w b R C → P.Compatible w a B b C →
        PairBound Q (hodgeVectors w a B m k p) H → PairBound R (hodgeVectors w b C m k p) (d*H) := by
  obtain ⟨c,hc,hi⟩ := exists_integral_action m k P.q P.rational_q
  let L := c • action m k P.q P.q
  obtain ⟨d,hd⟩ := uniform_pair_map Q R L
  refine ⟨d,fun {w p a b B C H} hB hC h hQ => ?_⟩
  have ht : MapsTo L.mulVec (hodgeVectors w a B m k p) (hodgeVectors w b C m k p) :=
    maps_vectors m k P.q hi hB.basis hC.basis h
  have he : L * rho m k (torusOperator w a B Complex.I) = rho m k (torusOperator w b C Complex.I) * L := by
    rw [show L = c • action m k P.q P.q from rfl,Matrix.smul_mul,Matrix.mul_smul,intertwines m k (h _ Complex.I_ne_zero)]
  apply hQ.transfer L.mulVecLin ht _ (fun v hv => hd hB hC he v hv (ht hv))
  obtain ⟨A,hA,hr,ha⟩ := h.exists_section hB hC
  obtain ⟨j,hj,hj'⟩ := exists_integral_action m k A hr
  intro v hv
  refine ⟨_,maps_vectors m k A hj' hC.basis hB.basis ha hv,c*j,mul_ne_zero hc hj,?_⟩
  change (c • action m k P.q P.q).mulVec ((j • action m k A A).mulVec v) = _
  rw [mulVec_mulVec,Matrix.smul_mul,Matrix.mul_smul,Rectangular.right_inv m k hA,smul_smul,smul_mulVec,one_mulVec]

theorem uniform_length_quotient (w : ℤ) (a : Fin r → ℤ) (b : Fin s → ℤ) :
    let t := basisFormats s (MatrixWords.characterDegree w b)
    ∃ d : ℕ, ∀ {B : Mat r} {C : Mat s} {H : ℕ}, Polarized w a Q B → Polarized w b R C → P.Compatible w a B b C →
      2 ≤ H → (∀ k ≤ t.2, ∀ p, PairBound Q (hodgeVectors w a B t.1 k p) H) → LengthBound w b R C (d*H) := by
  let t := basisFormats s (MatrixWords.characterDegree w b)
  choose d hd using fun j => P.uniform_pair_quotient Q R t.1 j
  let D := max 1 ((Finset.range (t.2+1)).sup d)
  refine ⟨D,fun {B C H} hB hC h hH hf => ⟨hH.trans (le_mul_of_one_le_left' (le_max_left _ _)),fun k hk p => ?_⟩⟩
  have hk' : d k ≤ D := (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  exact (hd k hB hC h (hf k hk p)).mono (Nat.mul_le_mul_right H hk')

end
end ZilberPink.Coordinates.MTQuotient
