import ZilberPink.RamifiedResultant
import ZilberPink.RamifiedProduct
import ZilberPink.LocalPacketHeight
import ZilberPink.LocalPacketEisenstein

/-!
# An irreducible norm polynomial for the whole plane fiber
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} {P : Ideal (𝓞 E)} {F : Polynomial (Polynomial (𝓞 E))} {d : ℕ}
    (h : Ramification P F d) {f : Polynomial (𝓞 E)}
    (he : f.map (Ideal.Quotient.mk P) = X^f.natDegree)
include h he

theorem Ramification.normPoly_reduced :
    (normPoly f F).map (Ideal.Quotient.mk P) = X^(f.natDegree*d) := by
  let φ := Ideal.Quotient.mk P
  let τ := mapRingHom φ
  have ht : (f.map C).map τ = X^f.natDegree := by
    rw [Polynomial.map_map,show τ.comp C = C.comp φ from mapRingHom_comp_C φ,← Polynomial.map_map,he]
    simp
  change τ (normPoly f F) = _
  rw [normPoly,← resultant_map_map,ht,resultant_X_pow_left _ _ _ natDegree_map_le,coeff_map]
  change ((F.coeff 0).map φ)^f.natDegree = _
  rw [h.reduced,← pow_mul,mul_comm]

theorem Ramification.normPoly_constant (hp : P.IsMaximal) (hf : f.Monic) (hc : f.coeff 0 ∉ P^2) :
    (normPoly f F).coeff 0 ∉ P^2 := by
  obtain ⟨q,hq,hq'⟩ := h.transverse
  have hd : (X*q).natDegree ≤ F.natDegree := by rw [← hq]; exact natDegree_map_le
  have hv := normPoly_eval (RingHom.id _) f F 0
  simp only [Polynomial.map_id] at hv
  rw [coeff_zero_eq_eval_zero,hv,Polynomial.map_id,show eval₂RingHom (RingHom.id (𝓞 E)) 0 = evalRingHom 0 from rfl,hq]
  exact linear_resultant hp hf he hc hq' hd

theorem Ramification.irreducible [NumberField E] (hp : P.IsMaximal) (hf : f.Monic)
    (hd : 0 < f.natDegree) (hc : f.coeff 0 ∉ P^2) (hs : (f.map (base E)).Separable) :
    Irreducible (embed (normPoly f F)) := by
  letI := hp
  have hinj : Function.Injective (base E) := (algebraMap E ℂ).injective.comp (IsFractionRing.injective (𝓞 E) E)
  obtain ⟨hm,hdeg⟩ := normPoly_monic_degree hf (base E) hs hinj h.degree
  have hie : (normPoly f F).IsEisensteinAt P := by
    constructor
    · rw [hm.leadingCoeff]
      exact P.one_notMem
    · intro n hn
      have ht := congrArg (fun p => Polynomial.coeff p n) (h.normPoly_reduced he)
      simp only [← hdeg,coeff_map,coeff_X_pow,if_neg hn.ne] at ht
      exact Ideal.Quotient.eq_zero_iff_mem.mp ht
    · exact h.normPoly_constant he hp hf hc
  apply hm.irreducible_iff_irreducible_map_fraction_map.mp
  exact hie.irreducible hp.isPrime hm.isPrimitive (hdeg.symm ▸ Nat.mul_pos hd h.pos)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
