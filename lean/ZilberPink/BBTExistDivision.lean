import ZilberPink.BBTExistGrowth
import ZilberPink.BBTExistApprox
import Mathlib.RingTheory.Filtration
import ZilberPink.AlgebraicLocalGenerators

/-!
# A holomorphic quotient gives divisibility in the algebraic local ring

In smooth local parameters the analytic vanishing order detects
membership in every power of the algebraic maximal ideal.
-/

/-!
## Testing divisibility modulo all powers of the local maximal ideal
-/

namespace ZilberPink.PrimeChart

open IsLocalRing
noncomputable section

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem dvd_of_approx {a b : R} (h : ∀ k : ℕ, ∃ u, a - b * u ∈ maximalIdeal R ^ (k+1)) : b ∣ a := by
  let I := maximalIdeal R
  let J := Ideal.span {b}
  let f := Ideal.Quotient.mk J
  have hb : f b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b))
  have ht : f a ∈ (⨅ k : ℕ, I^k • ⊤ : Submodule R (R ⧸ J)) := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨u,hu⟩ := h k
    have he : f a = (a - b * u) • (1 : R ⧸ J) := by
      rw [Algebra.smul_def,mul_one]
      change f a = f (a - b * u)
      rw [map_sub,map_mul,hb,zero_mul,sub_zero]
    rw [he]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ k) hu) Submodule.mem_top
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top',Submodule.mem_bot] at ht
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)

end
end ZilberPink.PrimeChart

/-! ## Divisibility in the local ring -/

namespace ZilberPink.PrimeChart

open Coordinates ComplexGerms MvPolynomial IsLocalRing Asymptotics Filter
open scoped Topology
noncomputable section

variable {n d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P} {g : Fin d → Coord P}
    {s : Vec d → Vec n}

private theorem eval_parameter (q : Pol d) {v : Vec n} (hv : v ∈ locus P) :
    character P hv (aeval g q) = eval (readTuple P g v) q := by
  rw [comp_aeval_apply]
  have he : (fun i => character P hv (g i)) = readTuple P g v := funext fun i => (readCoord_eq P hv _).symm
  rw [he]
  rfl

theorem LocalGenerators.mem_pow_of_growth (h : LocalGenerators P hx g)
    (hs : AnalyticAt ℂ s 0) (h₀ : s 0 = x) (hl : ∀ᶠ t in 𝓝 0, s t ∈ locus P ∧ readTuple P g (s t) = t)
    {a : Coord P} {k : ℕ} (ha : (fun t => readCoord P a (s t)) =O[𝓝 0] fun t => ‖t‖^(k+1)) :
    algebraMap (Coord P) (Local P hx) a ∈ maximalIdeal (Local P hx) ^ (k+1) := by
  obtain ⟨q,hq,hq'⟩ := h.approx a k
  have hr := growth_local hs h₀ (hl.mono fun _ h => h.1) (k+1) hq'
  have hz : q = 0 := by
    apply Jets.polynomial_eq_zero_of_vanishing hq
    apply (ha.sub hr).congr' _ .rfl
    filter_upwards [hl] with t ht
    simp only [readCoord_eq P ht.1,map_sub,sub_sub_cancel,eval_parameter,ht.2]
  simpa only [hz,map_zero,sub_zero] using hq'

theorem local_dvd_of_analytic (hx : x ∈ locus P) (h : RegularAt (locus P) x d)
    {f : Vec n → ℂ} (hf : AnalyticAt ℂ f x) {a b : Pol n}
    (he : ∀ᶠ v in 𝓝 x, v ∈ locus P → eval v a = eval v b * f v) :
    algebraMap (Coord P) (Local P hx) (coordMap P b) ∣ algebraMap (Coord P) (Local P hx) (coordMap P a) := by
  obtain ⟨hr,hd⟩ := (regularAt_iff_regularLocalRing P hx).mp h
  obtain ⟨g,hg⟩ := (regular_iff_generators P hx hd).mp hr
  obtain ⟨s,hs,h₀,hl⟩ := hg.analytic_parameter h
  have ht : Tendsto s (𝓝 0) (𝓝 x) := h₀ ▸ hs.continuousAt.tendsto
  apply dvd_of_approx
  intro k
  obtain ⟨q,_,hq⟩ := Jets.exists_taylor (hf.comp_of_eq hs h₀) k
  refine ⟨algebraMap (Coord P) (Local P hx) (aeval g q),?_⟩
  rw [← map_mul,← map_sub]
  apply hg.mem_pow_of_growth hs h₀ hl
  have hb : AnalyticAt ℂ (fun t => eval (s t) b) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hs) b
  apply ((hb.continuousAt.tendsto.isBigO_one ℝ).mul hq).congr' _ (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [hl,ht.eventually he] with t hl he
  simp only [readCoord_eq P hl.1,map_sub,map_mul,character_coordMap,eval_parameter,hl.2,he hl.1,
    Function.comp_apply,mul_sub]

end
end ZilberPink.PrimeChart
