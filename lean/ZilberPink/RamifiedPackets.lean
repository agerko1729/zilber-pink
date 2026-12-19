import ZilberPink.RamifiedOrbit
import ZilberPink.LocalPacketSource

/-!
# Simultaneous embedding packets for plane curves
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} [NumberField E] {P : Ideal (𝓞 E)} {k m : ℕ} {z : ℂ} {L : ℝ}
    (hs : Source P k m z L) (hp : P.IsPrime) (hk : (k:𝓞 E) ∈ P) (hm : 2 ≤ m)
include hs hp hk hm

theorem source_equation :
    ∃ f : Polynomial (𝓞 E), f.Monic ∧ f.natDegree = m ∧ (f.map (base E)).Separable ∧
      (f.map (base E)).eval z = 0 ∧ f.map (Ideal.Quotient.mk P) = X^f.natDegree ∧ f.coeff 0 ∉ P^2 := by
  obtain ⟨c,q,hc,hc',hq,_,hz⟩ := hs
  let f := perturb m c k q
  have hi : Irreducible (embed f) := by
    simpa [embed,f] using perturb_irreducible hq hp hm hc hc' hk (ramified_pow P (n:=1) zero_lt_one)
  have hd : f.natDegree = m := perturb_degree hq
  refine ⟨f,perturb_monic hq,hd,?_,view_embed f ▸ hz,?_,?_⟩
  · rw [← view_embed]; exact hi.separable.map
  · rw [hd]
    let φ := Ideal.Quotient.mk P
    change f.map φ = _
    simp only [f,perturb,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      show φ c = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hc,
      show φ (k:𝓞 E) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hk,
      C_0,zero_pow two_ne_zero,zero_mul,add_zero]
  · rw [coeff_zero_eq_eval_zero]
    simp only [f,perturb,eval_add,eval_pow,eval_X,zero_pow (show m ≠ 0 by omega),zero_add,eval_mul,eval_C]
    intro he
    apply hc'
    have hh := (P^2).sub_mem he ((P^2).mul_mem_right (q.eval 0) (Ideal.pow_mem_pow hk 2))
    rwa [add_sub_cancel_right] at hh

variable {F : Polynomial (Polynomial (𝓞 E))} {d : ℕ} (h : Ramification P F d)
include h

theorem Ramification.orbit (hk' : 0 < k) :
    (fiber (base E) F z).Separable ∧ Transitive E z (fiber (base E) F z) := by
  obtain ⟨f,hf,hd,hs,hz,he,hc⟩ := source_equation hs hp hk hm
  have hn : P ≠ ⊥ := by
    intro hv
    rw [hv,Ideal.mem_bot] at hk
    exact hk'.ne' (Nat.cast_eq_zero.mp hk)
  exact transitive_of_norm hf hs hz (h.irreducible he (hp.isMaximal_of_ne_bot hn) hf (by omega) hc hs)

omit hp hk hm h in
theorem packet_of_orbit (hpos : 0 < d)
    (hmon : (fiber (base E) F z).Monic ∧ (fiber (base E) F z).natDegree = d)
    (horb : (fiber (base E) F z).Separable ∧ Transitive E z (fiber (base E) F z)) (hg : Gaussian.field ≤ E)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (Module.finrank ℚ E:ℝ)*m*A ≤ B) :
    PacketBound E z A B (fiber (base E) F z) := by
  obtain ⟨J,hJ,he,hz,hd⟩ := hs.field
  letI := hJ
  let y : J := ⟨z,hz⟩
  let τ := coeffMap (IntermediateField.inclusion he).toRingHom
  let v := fiber τ F y
  have hv : view v = fiber (base E) F z := fiber_map τ (algebraMap J ℂ) F y
  obtain ⟨hs',ht⟩ := horb
  obtain ⟨hm',hd'⟩ := hmon
  rw [← hv] at hs' ht hm' hd' ⊢
  have hmon : v.Monic := by
    apply (algebraMap J ℂ).injective
    rw [← leadingCoeff_map_of_injective (algebraMap J ℂ).injective,map_one]
    exact hm'
  have hB' : (Module.finrank ℚ J:ℝ)*A ≤ B :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hA).trans hB
  exact packetBound_of_transitive (hg (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
    he hz hmon (hd'.symm ▸ hpos) hs' ht hA hB'

theorem Ramification.packet (hk' : 0 < k) (hg : Gaussian.field ≤ E)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (Module.finrank ℚ E:ℝ)*m*A ≤ B) :
    PacketBound E z A B (fiber (base E) F z) :=
  packet_of_orbit hs h.pos (h.degree z) (h.orbit hs hp hk hm hk') hg hA hB

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
