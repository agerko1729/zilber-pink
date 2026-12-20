import ZilberPink.SchneiderSmoothPair
import ZilberPink.SchneiderTranslate
import ZilberPink.SchneiderPole
import ZilberPink.SchneiderPreserve

/-!
# Transversality of the irrational elliptic direction
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

namespace Curve

variable (D : Curve) {β u : ℂ}

theorem regular_line (hu : u ∉ D.L.lattice) (β : ℂ) : ∀ᶠ z in 𝓝 (0:ℂ), u+β*z ∉ D.L.lattice := by
  have ht : Tendsto (fun z : ℂ => u+β*z) (𝓝 0) (𝓝 u) := by
    simpa using (show ContinuousAt (fun z : ℂ => u+β*z) 0 by fun_prop).tendsto
  exact ht.eventually (D.L.isClosed_lattice.isOpen_compl.mem_nhds hu)

theorem line_zero_deriv (hu : u ∉ D.L.lattice) (β : ℂ) :
    deriv (D.line u β) 0 = D.yFn u * (β/D.w) := by
  simpa using (D.line_deriv (D.regular_line hu β).self_of_nhds).deriv

private theorem choose_sign (a b β : ℂ) (ha : a ≠ 0) (hb : β.im ≠ 0) :
    ∃ γ : ℂ, γ.im ≠ 0 ∧ γ^2 = β^2 ∧ a - b*γ ≠ 0 := by
  by_cases h : a - b*β = 0
  · refine ⟨-β,by simpa using hb,by ring,fun he => ?_⟩
    apply ha
    linear_combination (h+he)/2
  exact ⟨β,hb,rfl,h⟩

theorem transverse (hβ : β.im ≠ 0) (P : Bivar) (hi : Irreducible P)
    (hp : 0 < P.natDegree) (hq : 0 < innerDegree P) :
    ¬ P ∣ tangency (D.equation 1) (D.equation β) P := by
  intro hd
  obtain ⟨x,y,hh,hx,ha⟩ := smooth_pair (D.equation_ne one_ne_zero) hi hp hq
  obtain ⟨u,hu,rfl⟩ := D.surjective x
  obtain ⟨v,hv,rfl⟩ := D.surjective y
  let a := value P.derivative (D.xFn u) (D.xFn v)*D.yFn u
  let b := value (partialY P) (D.xFn u) (D.xFn v)*D.yFn v
  have h₁ : a ≠ 0 := by
    refine mul_ne_zero hx fun h => ?_
    apply ha
    rw [equation,eval_mul,← D.cubic_eval hu,h,zero_pow (by decide),mul_zero]
  have h₂ : b ≠ 0 := by
    obtain ⟨Q,hQ⟩ := hd
    have he := value_tangency (D.equation 1) (D.equation β) P (D.xFn u) (D.xFn v)
    rw [hQ,value_mul,hh,zero_mul] at he
    have hne : value (partialY P) (D.xFn u) (D.xFn v)^2 * (D.equation β).eval (D.xFn v) ≠ 0 :=
      (sub_eq_zero.mp he.symm) ▸ mul_ne_zero (pow_ne_zero 2 hx) ha
    intro h
    apply hne
    unfold b at h
    rw [equation,eval_mul,eval_C,← D.cubic_eval hv,mul_left_comm,← mul_pow,h,zero_pow (by decide),mul_zero]
  obtain ⟨γ,hγ,hg,hn⟩ := choose_sign a b β h₁ hβ
  have he : D.equation γ = D.equation β := by simp only [equation,div_pow,hg]
  have hU := D.regular_line hu 1
  have hV := D.regular_line hv γ
  apply D.no_relation hγ hu hv h₂
  refine preserve hd (D.line_analytic hU.self_of_nhds) (D.line_analytic hV.self_of_nhds)
    (by simpa only [line_zero] using hh) ?_ ?_
  · rw [line_zero,line_zero,D.line_zero_deriv hu,D.line_zero_deriv hv]
    convert div_ne_zero hn D.hw using 1
    unfold a b
    ring
  filter_upwards [hU,hV] with z hz hz'
  exact ⟨D.line_sq hz,he ▸ D.line_sq hz'⟩

end Curve
end
end ZilberPink.Schneider
