import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# Valuation one for a resultant at a simple root
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem resultant_monic {f g : Polynomial R} (hf : f.Monic) {n : ℕ} (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = f.resultant g := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,show f.coeff f.natDegree = 1 from hf,one_pow,one_mul]

variable {f q : Polynomial R} {P : Ideal R} (hp : P.IsMaximal)
    (hf : f.Monic) (he : f.map (Ideal.Quotient.mk P) = X^f.natDegree)
    (hc : f.coeff 0 ∉ P^2) (hq : q.coeff 0 ∉ P)
include hp he hq

omit [IsDomain R] in
private theorem resultant_away : f.resultant q ∉ P := by
  letI := hp
  let φ := Ideal.Quotient.mk P
  have h : φ (f.resultant q) = (φ (q.coeff 0)) ^ f.natDegree := by
    rw [← resultant_map_map,he,resultant_X_pow_left _ _ _ natDegree_map_le,coeff_map]
  rw [← Ideal.Quotient.eq_zero_iff_mem,h]
  exact pow_ne_zero _ (fun hh => hq (Ideal.Quotient.eq_zero_iff_mem.mp hh))

include hf hc

theorem linear_resultant {n : ℕ} (hn : (X*q).natDegree ≤ n) :
    f.resultant (X*q) f.natDegree n ∉ P^2 := by
  have hq' : q ≠ 0 := fun hh => hq (by rw [hh,coeff_zero]; exact P.zero_mem)
  rw [resultant_monic hf hn,natDegree_mul X_ne_zero hq',resultant_mul_right _ _ _ _ le_rfl]
  have hr : (P^2).radical = P := (P.radical_pow (by decide)).trans hp.isPrime.radical
  have hpr : (P^2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (hr.symm ▸ hp)
  intro hh
  have hv : f.resultant X ∈ P^2 :=
    ((Ideal.isPrimary_iff.mp hpr).2 hh).resolve_right (by rw [hr]; exact resultant_away hp he hq)
  have hx : f.resultant X = (-1)^f.natDegree * f.coeff 0 := by
    rw [natDegree_X,← pow_one (X : Polynomial R),resultant_X_pow_right _ _ _ le_rfl,mul_one,pow_one]
  rw [hx] at hv
  have h' := (P^2).mul_mem_left ((-1)^f.natDegree) hv
  apply hc
  simpa only [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow] using h'

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
