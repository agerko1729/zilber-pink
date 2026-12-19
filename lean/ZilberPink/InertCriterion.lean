import ZilberPink.InertNorm
import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# A local irreducibility criterion at a closed point of the fiber

The entire reduced fiber can be supported at
one closed point of arbitrary residue degree.
Its equation divides the fiber at zero before
reduction. The linear term in the projected
direction is nonzero at that closed point.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

variable {R : Type} [CommRing R] [IsDomain R]
    {P : Ideal R} {f q : Polynomial R} {F G : Polynomial (Polynomial R)}

omit [IsDomain R] in
theorem normPoly_reduced (he : f.map (Ideal.Quotient.mk P) = X^f.natDegree) :
    (normPoly f F).map (Ideal.Quotient.mk P) = ((F.coeff 0).map (Ideal.Quotient.mk P))^f.natDegree := by
  let φ := Ideal.Quotient.mk P
  let τ := mapRingHom φ
  have ht : (f.map C).map τ = X^f.natDegree := by
    rw [Polynomial.map_map,show τ.comp C = C.comp φ from mapRingHom_comp_C φ,← Polynomial.map_map,he]
    simp
  change τ (normPoly f F) = _
  rw [normPoly,← resultant_map_map,ht,resultant_X_pow_left _ _ _ natDegree_map_le,coeff_map]
  rfl

omit [IsDomain R] in
private theorem signCoeff_notMem (h : f.coeff 0 ∉ P^2) : signCoeff f ∉ P^2 := by
  intro hc
  apply h
  have hh := (P^2).mul_mem_left ((-1)^f.natDegree) hc
  simpa only [signCoeff,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow] using hh

theorem mod_normPoly_ne {v : Polynomial R} (he : F = X*G + C (q*v)) (hp : P.IsMaximal)
    (hq : q.Monic) (hi : Prime (q.map (Ideal.Quotient.mk P)))
    (ht : ¬ q.map (Ideal.Quotient.mk P) ∣ (G.coeff 0).map (Ideal.Quotient.mk P))
    (hf : f.map (Ideal.Quotient.mk P) = X^f.natDegree) (hc : f.coeff 0 ∉ P^2) :
    (normPoly f F %ₘ q).map (Ideal.Quotient.mk (P^2)) ≠ 0 := by
  letI := hp
  let φ := Ideal.Quotient.mk P
  let p := normPoly f G %ₘ q
  have hg : G ≠ 0 := by intro h; rw [h,coeff_zero,Polynomial.map_zero] at ht; exact ht (dvd_zero _)
  have hn : p.map φ ≠ 0 := by
    unfold p
    rw [map_modByMonic _ hq,normPoly_reduced hf]
    exact fun h => ht (hi.dvd_of_dvd_pow ((modByMonic_eq_zero_iff_dvd (hq.map φ)).mp h))
  have hr : (P^2).radical = P := (P.radical_pow (by decide)).trans hp.isPrime.radical
  have hpr : (P^2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (hr.symm ▸ hp)
  intro h
  rw [normPoly_mod hq hg he] at h
  apply hn
  ext n
  have hv := congrArg (fun t => Polynomial.coeff t n) h
  simp only [coeff_map,coeff_C_mul,coeff_zero,Ideal.Quotient.eq_zero_iff_mem] at hv
  have hb := ((Ideal.isPrimary_iff.mp hpr).2 hv).resolve_left (signCoeff_notMem hc)
  rw [hr] at hb
  rw [coeff_map,coeff_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact hb

theorem normPoly_irreducible {v : Polynomial R} (he : F = X*G + C (q*v)) (hp : P.IsMaximal)
    (hq : q.Monic) (hi : Prime (q.map (Ideal.Quotient.mk P)))
    (ht : ¬ q.map (Ideal.Quotient.mk P) ∣ (G.coeff 0).map (Ideal.Quotient.mk P))
    {n : ℕ} (hd : (F.coeff 0).map (Ideal.Quotient.mk P) = (q.map (Ideal.Quotient.mk P))^n)
    (hf : f.map (Ideal.Quotient.mk P) = X^f.natDegree) (hc : f.coeff 0 ∉ P^2)
    (hm : (normPoly f F).Monic) (hdeg : 0 < (normPoly f F).natDegree) : Irreducible (normPoly f F) := by
  letI := hp
  letI := Ideal.Quotient.field P
  let K := R ⧸ P
  have heq : algebraMap R K = Ideal.Quotient.mk P := rfl
  have hq' : Irreducible (q.map (algebraMap R K)) := by rw [heq]; exact hi.irreducible
  refine generalizedEisenstein (K:=K) (f:=normPoly f F) (p:=n*f.natDegree) hq' hq hm.isPrimitive hdeg ?_ ?_ ?_
  · rw [hm.leadingCoeff,map_one]; exact one_ne_zero
  · rw [heq,hm.leadingCoeff,map_one,C_1,one_mul,normPoly_reduced hf,hd,← pow_mul]
  · rw [heq,P.mk_ker]
    exact mod_normPoly_ne he hp hq hi ht hf hc

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
