import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ZilberPink.WeierstrassDefs

/-!
# The remainder at a germ of finite order

At the central parameter the lower coefficients of the remainder
vanish and the quotient is a unit. Differentiating division in a
coefficient direction in the kernel of the remainder differential
then forces all coefficients of that direction to vanish.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter
open scoped Topology

variable {d m : ℕ}

private theorem lower_continuous (c : Vec m) : Continuous (lower c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)

/-- A polynomial of degree below `m` cannot vanish to order `m`
unless all its coefficients vanish. A continuous unit and a
continuous quotient suffice. -/
theorem lower_zero_of_divisible (c : Vec m) {u v : ℂ → ℂ}
    (hu : ContinuousAt u 0) (hu₀ : u 0 ≠ 0) (hv : ContinuousAt v 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), lower c z * u z = z ^ m * v z) :
    c = 0 ∧ v 0 = 0 := by
  have h₀ (k : ℕ) (b : Vec k)
      (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), lower b z * u z = z ^ k * v z) :
      lower b 0 * u 0 = 0 ^ k * v 0 := by
    have h₁ := ((lower_continuous b).continuousAt.mul hu).tendsto
    have h₂ := ((continuousAt_id.pow k).mul hv).tendsto
    exact tendsto_nhds_unique_of_eventuallyEq (h₁.mono_left nhdsWithin_le_nhds)
      (h₂.mono_left nhdsWithin_le_nhds) h
  induction m with
  | zero =>
    have hc : c = 0 := Subsingleton.elim _ _
    exact ⟨hc, by simpa only [hc, lower_zero, zero_mul, pow_zero, one_mul] using (h₀ _ _ he).symm⟩
  | succ m ih =>
    have h : c 0 * u 0 = 0 := by simpa [lower_succ] using h₀ _ _ he
    have hc := (mul_eq_zero.mp h).resolve_right hu₀
    have ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), lower (Fin.tail c) z * u z = z ^ m * v z := by
      filter_upwards [he, self_mem_nhdsWithin] with z hz hn
      rw [lower_succ, hc, zero_add, pow_succ', mul_assoc, mul_assoc] at hz
      exact mul_left_cancel₀ hn hz
    obtain ⟨ht, hv'⟩ := ih _ ht
    exact ⟨funext (Fin.cases hc (fun i => congrFun ht i)), hv'⟩

variable {f : Vec d × ℂ → ℂ} {R : Vec d × Vec m → Vec m}
  {U : (Vec d × Vec m) × ℂ → ℂ}

/-- Division by the central monomial has zero remainder and a unit quotient. -/
theorem division_center (hf : AnalyticAt ℂ f 0)
    (ho : analyticOrderAt (fun z : ℂ => f (0, z)) 0 = (m : ℕ∞))
    (hU : AnalyticAt ℂ U 0)
    (he : ∀ᶠ p in 𝓝 0, f (p.1.1, p.2) = lower (R p.1) p.2 + monic p.1.2 p.2 * U p) :
    R 0 = 0 ∧ U 0 ≠ 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => f (0, z)) 0 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨g, hg, hn, hfg⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  have ht : Tendsto (fun z : ℂ => ((0 : Vec d × Vec m), z)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hv : ContinuousAt (fun z : ℂ => g z - U (0, z)) 0 :=
    hg.continuousAt.sub (hU.continuousAt.comp_of_eq ht rfl)
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), lower (R 0) z * 1 = z ^ m * (g z - U (0, z)) := by
    filter_upwards [ht.eventually he, hfg] with z hz hg'
    change f (0, z) = lower (R 0) z + monic (0 : Vec m) z * U (0, z) at hz
    rw [hg', sub_zero, smul_eq_mul, monic_zero] at hz
    rw [mul_one, mul_sub, hz, add_sub_cancel_right]
  obtain ⟨hR, hu⟩ := lower_zero_of_divisible (R 0) (u := fun _ => 1)
    continuousAt_const one_ne_zero hv (hd.filter_mono nhdsWithin_le_nhds)
  exact ⟨hR, (sub_eq_zero.mp hu) ▸ hn⟩

private noncomputable def lowerMap (m : ℕ) (z : ℂ) : Vec m →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => lower c z
      map_add' := by simp [lower, add_mul, Finset.sum_add_distrib]
      map_smul' := by simp [lower, mul_assoc, Finset.mul_sum] }

/-- Variation of the lower coefficients changes the remainder by
multiplication by the negative central quotient modulo `z ^ m`. -/
theorem division_differential (hR : AnalyticAt ℂ R 0) (hU : AnalyticAt ℂ U 0)
    (he : ∀ᶠ p in 𝓝 0, f (p.1.1, p.2) = lower (R p.1) p.2 + monic p.1.2 p.2 * U p)
    (v : Vec m) :
    ∀ᶠ z in 𝓝 (0 : ℂ), lower (fderiv ℂ R 0 (0, v)) z +
      (lower v z * U (0, z) + z ^ m * fderiv ℂ U (0, z) ((0, v), 0)) = 0 := by
  have ht : Tendsto (fun z : ℂ => ((0 : Vec d × Vec m), z)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hv : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hb : HasDerivAt (fun t : ℂ => ((0 : Vec d), t • v)) (0, v) 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : Vec d)).prodMk hv
  have hr : HasDerivAt (fun t : ℂ => R (0, t • v)) (fderiv ℂ R 0 (0, v)) 0 :=
    hR.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb (by simp only [zero_smul, Prod.mk_zero_zero])
  filter_upwards [ht.eventually he.eventually_nhds, ht.eventually hU.eventually_analyticAt] with z hez hu
  have hc : HasDerivAt (fun t : ℂ => (((0 : Vec d), t • v), z)) ((0, v), 0) 0 :=
    hb.prodMk (hasDerivAt_const (0 : ℂ) z)
  have hz : Tendsto (fun t : ℂ => (((0 : Vec d), t • v), z)) (𝓝 0) (𝓝 (0, z)) := by
    simpa only [zero_smul, Prod.mk_zero_zero] using hc.continuousAt.tendsto
  have hrel : (fun t : ℂ => lower (R (0, t • v)) z + monic (t • v) z * U ((0, t • v), z))
      =ᶠ[𝓝 0] fun _ => f (0, z) :=
    (hz.eventually hez).mono fun _ h => h.symm
  have hd : HasDerivAt (fun t : ℂ => U ((0, t • v), z)) (fderiv ℂ U (0, z) ((0, v), 0)) 0 :=
    hu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp only [zero_smul, Prod.mk_zero_zero])
  have hl : HasDerivAt (fun t : ℂ => lower (R (0, t • v)) z) (lower (fderiv ℂ R 0 (0, v)) z) 0 :=
    (lowerMap m z).hasFDerivAt.comp_hasDerivAt 0 hr
  have hm : HasDerivAt (fun t : ℂ => monic (t • v) z) (lower v z) 0 :=
    ((lowerMap m z).hasFDerivAt.comp_hasDerivAt 0 hv).add_const (z ^ m)
  have h := (hl.add (hm.mul hd)).unique ((hasDerivAt_const 0 (f (0, z))).congr_of_eventuallyEq hrel)
  simpa only [zero_smul, Prod.mk_zero_zero, monic_zero] using h

/-- The derivative with respect to the coefficient vector is invertible. -/
theorem division_bijective (hR : AnalyticAt ℂ R 0) (hU : AnalyticAt ℂ U 0) (hu : U 0 ≠ 0)
    (he : ∀ᶠ p in 𝓝 0, f (p.1.1, p.2) = lower (R p.1) p.2 + monic p.1.2 p.2 * U p) :
    Function.Bijective (fun v : Vec m => fderiv ℂ R 0 (0, v)) := by
  let D := (fderiv ℂ R 0).toLinearMap.comp (LinearMap.inr ℂ (Vec d) (Vec m))
  have hi : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℂ R 0 (0, v) = 0 at hv
    have ht : ContinuousAt (fun z : ℂ => ((0 : Vec d × Vec m), z)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have hc := hU.continuousAt.comp_of_eq ht rfl
    have hd : ContinuousAt (fun z : ℂ => - fderiv ℂ U (0, z) ((0, v), 0)) 0 :=
      ((hU.fderiv.continuousAt.comp_of_eq ht rfl).clm_apply continuousAt_const).neg
    have ha : ∀ᶠ z in 𝓝 (0 : ℂ), lower v z * U (0, z) = z ^ m * - fderiv ℂ U (0, z) ((0, v), 0) := by
      filter_upwards [division_differential hR hU he v] with z hz
      rw [hv, lower_zero, zero_add, add_eq_zero_iff_eq_neg, ← mul_neg] at hz
      exact hz
    exact (lower_zero_of_divisible v hc hu hd (ha.filter_mono nhdsWithin_le_nhds)).1
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

end ZilberPink.Coordinates.Weierstrass
