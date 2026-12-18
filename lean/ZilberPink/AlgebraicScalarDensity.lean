import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Density of algebraic complex numbers

Rational choices for both real coordinates give an algebraic
number in any specified complex neighborhood.
-/

namespace ZilberPink.Specialization

open scoped Topology

theorem algebraic_near (x : ℂ) {U : Set ℂ} (hU : U ∈ 𝓝 x) :
    ∃ z ∈ U, IsAlgebraic ℚ z := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hf : Continuous f := by unfold f; fun_prop
  have hx : f (x.re, x.im) = x := Complex.re_add_im x
  have hv : f ⁻¹' U ∈ 𝓝 (x.re, x.im) :=
    hf.continuousAt.preimage_mem_nhds (by rwa [hx])
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨⟨p, q⟩, hpq⟩ := (hd.prodMap hd).mem_nhds hv
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · simpa [f] using hpq
  · exact (isAlgebraic_rat ℚ p).add ((isAlgebraic_rat ℚ q).mul Complex.isIntegral_rat_I.isAlgebraic)

end ZilberPink.Specialization
