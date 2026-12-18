import ZilberPink.CurveAction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# An orbit coordinate for a finite action on a curve germ

The weighted sum of the action maps linearizes the germs.
The exponent is the order of the image of the derivative
character, allowing an ineffective action.
-/

namespace ZilberPink.ComplexGerms.CurveAction

open Filter Set
open scoped Topology

variable {H : Type} [Group H] (G : CurveAction H)

/-- The one-dimensional representation on the tangent space. -/
noncomputable def character : H →* ℂ where
  toFun e := deriv (G.act e) 0
  map_one' := ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq G.one).deriv
  map_mul' e f := by
    have he := (G.analytic e).differentiableAt.hasDerivAt
    have hf := (G.analytic f).differentiableAt.hasDerivAt
    exact ((he.comp_of_eq 0 hf (G.fix f).symm).congr_of_eventuallyEq (G.mul e f)).deriv

variable [Finite H]

/-- Average the germs with inverse derivative weights.
The sum before division already gives an invertible coordinate. -/
theorem exists_equivariant_parameter :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧ deriv p 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ e, p (G.act e t) = G.character e * p t := by
  classical
  letI := Fintype.ofFinite H
  let χ := G.character
  let p := fun t => ∑ e, χ e⁻¹ * G.act e t
  have h (e : H) : χ e⁻¹ * χ e = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have ha : AnalyticAt ℂ p 0 :=
    Finset.analyticAt_fun_sum _ fun e _ => analyticAt_const.fun_mul (G.analytic e)
  have hd (e : H) : HasDerivAt (fun t => χ e⁻¹ * G.act e t) 1 0 := by
    rw [← h e]
    exact (G.analytic e).differentiableAt.hasDerivAt.const_mul _
  have he : deriv p 0 = Fintype.card H := by
    simpa [p] using (HasDerivAt.fun_sum (u := Finset.univ) fun e _ => hd e).deriv
  refine ⟨p, ha, by simp [p, G.fix], he.symm ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero, ?_⟩
  apply eventually_all.mpr
  intro e
  filter_upwards [eventually_all.mpr (fun f => G.mul f e)] with t ht
  change (∑ f, χ f⁻¹ * G.act f (G.act e t)) = χ e * ∑ f, χ f⁻¹ * G.act f t
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight e) _ _ fun f => ?_
  change χ f⁻¹ * G.act f (G.act e t) = χ e * (χ (f * e)⁻¹ * G.act (f * e) t)
  rw [ht, ← mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left]

private theorem exists_character_power (χ : H →* ℂ) :
    ∃ n : ℕ, 0 < n ∧ ∀ z w : ℂ, z ^ n = w ^ n ↔ ∃ e, χ e * z = w := by
  classical
  let S := χ.toHomUnits.range
  haveI : Finite S := (finite_range χ.toHomUnits).to_subtype
  let n := Nat.card S
  have hn : 0 < n := Nat.card_pos
  haveI : NeZero n := ⟨hn.ne'⟩
  have hs : S ≤ rootsOfUnity n ℂ := by
    intro u hu
    exact (mem_rootsOfUnity n u).mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : S))))
  have heq : S = rootsOfUnity n ℂ := by
    apply SetLike.ext'
    have ht : (rootsOfUnity n ℂ : Set ℂˣ).Finite :=
      (inferInstance : Finite (rootsOfUnity n ℂ))
    refine eq_of_subset_of_ncard_le hs ?_ ht
    change Nat.card (rootsOfUnity n ℂ) ≤ n
    rw [Nat.card_eq_fintype_card]
    exact card_rootsOfUnity ℂ n
  refine ⟨n, hn, fun z w => ?_⟩
  constructor
  · intro h
    by_cases hz : z = 0
    · have hw : w = 0 := by simpa [hz, hn.ne'] using h.symm
      exact ⟨1, by simp [hz, hw]⟩
    have hr : (w / z) ^ n = 1 := by rw [div_pow, ← h, div_self (pow_ne_zero _ hz)]
    have hu : w / z ≠ 0 := by intro hh; simp [hh, hn.ne'] at hr
    let u := Units.mk0 (w / z) hu
    have hm : u ∈ S := heq.symm ▸ (mem_rootsOfUnity' n u).mpr hr
    obtain ⟨e, he⟩ := hm
    have hh : χ e = w / z := congrArg Units.val he
    exact ⟨e, (eq_div_iff hz).mp hh⟩
  · rintro ⟨e, rfl⟩
    have he : χ e ^ n = 1 := (mem_rootsOfUnity' n (χ.toHomUnits e)).mp (hs ⟨e, rfl⟩)
    rw [mul_pow, he, one_mul]

/-- A power of a local analytic coordinate separates exactly
the orbits, including at the fixed point. -/
theorem exists_invariant_parameter :
    ∃ (n : ℕ) (p : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧ deriv p 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 ((0 : ℂ), (0 : ℂ)), (p x.1 ^ n = p x.2 ^ n ↔ ∃ e, G.act e x.1 = x.2) := by
  obtain ⟨p, ha, h₀, hd, hp⟩ := G.exists_equivariant_parameter
  obtain ⟨n, hn, he⟩ := exists_character_power G.character
  refine ⟨n, p, hn, ha, h₀, hd, ?_⟩
  let q := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hi : ∀ᶠ t in 𝓝 (0 : ℂ), q (p t) = t := ha.hasStrictDerivAt.eventually_left_inverse hd
  have ht (e : H) : Tendsto (G.act e) (𝓝 0) (𝓝 0) := by
    simpa only [G.fix e] using (G.analytic e).continuousAt.tendsto
  have hh := eventually_all.mpr fun e => (ht e).eventually hi
  filter_upwards [(continuous_fst.tendsto (0, 0)).eventually (hp.and hh),
    (continuous_snd.tendsto (0, 0)).eventually hi] with x hx hy
  rw [he]
  refine exists_congr fun e => ?_
  rw [← hx.1 e]
  exact ⟨fun h => (hx.2 e).symm.trans ((congrArg q h).trans hy), congrArg p⟩

end ZilberPink.ComplexGerms.CurveAction
