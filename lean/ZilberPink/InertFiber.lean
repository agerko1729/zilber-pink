import ZilberPink.InertCriterion
import ZilberPink.RamifiedPackets

/-!
# Simultaneous conjugates via a closed point of the reduced fiber

The irreducible equation of that point may have
any degree. In particular an unramified cover
can also satisfy this criterion.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} {P : Ideal (𝓞 E)} {F : Polynomial (Polynomial (𝓞 E))} {d : ℕ}

structure PrimeFiber (P : Ideal (𝓞 E)) (F : Polynomial (Polynomial (𝓞 E))) (d : ℕ) : Prop where
  pos : 0 < d
  degree : ∀ x : ℂ, (fiber (base E) F x).Monic ∧ (fiber (base E) F x).natDegree = d
  residue : ∃ (q v : Polynomial (𝓞 E)) (G : Polynomial (Polynomial (𝓞 E))) (n : ℕ),
    F = X*G + C (q*v) ∧ q.Monic ∧ Prime (q.map (Ideal.Quotient.mk P)) ∧
    ¬ q.map (Ideal.Quotient.mk P) ∣ (G.coeff 0).map (Ideal.Quotient.mk P) ∧
    (F.coeff 0).map (Ideal.Quotient.mk P) = (q.map (Ideal.Quotient.mk P))^n

variable [NumberField E] {k m : ℕ} {z : ℂ} {L : ℝ}
    (hs : Source P k m z L) (hp : P.IsPrime) (hk : (k:𝓞 E) ∈ P) (hm : 2 ≤ m)
    (h : PrimeFiber P F d)
include hs hp hk hm h

theorem PrimeFiber.orbit (hk' : 0 < k) :
    (fiber (base E) F z).Separable ∧ Transitive E z (fiber (base E) F z) := by
  obtain ⟨f,hf,hd,hs,hz,he,hc⟩ := source_equation hs hp hk hm
  have hn : P ≠ ⊥ := by
    intro hv
    rw [hv,Ideal.mem_bot] at hk
    exact hk'.ne' (Nat.cast_eq_zero.mp hk)
  have hinj : Function.Injective (base E) := (algebraMap E ℂ).injective.comp (IsFractionRing.injective (𝓞 E) E)
  obtain ⟨hmon,hdeg⟩ := normPoly_monic_degree hf (base E) hs hinj h.degree
  have hpos : 0 < (normPoly f F).natDegree := by rw [hdeg,hd]; exact Nat.mul_pos (by omega) h.pos
  apply transitive_of_norm hf hs hz
  apply hmon.irreducible_iff_irreducible_map_fraction_map.mp
  obtain ⟨q,v,G,n,heq,hq,hi,ht,hred⟩ := h.residue
  exact normPoly_irreducible heq (hp.isMaximal_of_ne_bot hn) hq hi ht hred he hc hmon hpos

theorem PrimeFiber.packet (hk' : 0 < k) (hg : Gaussian.field ≤ E)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (Module.finrank ℚ E:ℝ)*m*A ≤ B) :
    PacketBound E z A B (fiber (base E) F z) :=
  packet_of_orbit hs h.pos (h.degree z) (h.orbit hs hp hk hm hk') hg hA hB

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
