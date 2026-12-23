import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IntermediateField.Basic
import ZilberPink.BKUFieldPositiveRegular

/-!
# Regular functions from invariance under field automorphisms
-/

/-!
## Removing poles from a continuous rational germ

The complex germ of a prime hypersurface through the center is
Zariski dense in that hypersurface. Cancel prime factors vanishing
there, then solve the denominator equation over the original field
by separating linearly independent coefficients.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open MvPolynomial PrimeChart Set Filter
open scoped Topology
noncomputable section

variable {d : ℕ} {x : Vec d} {f : Vec d → ℂ} {p q : Pol d}

private theorem cancel_germ (hq : q ≠ 0) (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : ∀ᶠ y in 𝓝 x, eval y q * f y = 0) : ∀ᶠ y in 𝓝 x, f y = 0 := by
  filter_upwards [hf, eventually_eventually_nhds.mpr h] with y hy hu
  by_contra hn
  obtain ⟨z, hz, he, hn'⟩ := ((frequently_eval_ne hq y).and_eventually (hu.and (hy.eventually_ne hn))).exists
  exact mul_ne_zero hz hn' he

private theorem dvd_of_germ (hq : Prime q) (hx : eval x q = 0)
    (h : ∀ᶠ y in 𝓝 x, eval y q = 0 → eval y p = 0) : q ∣ p := by
  let P : Spec d := ⟨Ideal.span {q}, (Ideal.span_singleton_prime hq.ne_zero).mpr hq⟩
  have hp : x ∈ PrimeChart.locus P := by
    intro r hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hx, zero_mul]
  by_contra hn
  obtain ⟨y, ⟨hy, ht⟩, he⟩ := ((frequently_mem_locus_ne P hp (mt Ideal.mem_span_singleton.mp hn)).and_eventually h).exists
  exact ht (he (hy q (Ideal.mem_span_singleton.mpr dvd_rfl)))

private theorem complex_fraction (hq : q ≠ 0) (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : ∀ᶠ y in 𝓝 x, eval y q * f y = eval y p) :
    ∃ a b : Pol d, eval x b ≠ 0 ∧ q * a = p * b := by
  induction q using UniqueFactorizationMonoid.induction_on_prime generalizing p f with
  | h₁ => exact (hq rfl).elim
  | h₂ q hu => exact ⟨p, q, (hu.map (eval x)).ne_zero, mul_comm _ _⟩
  | h₃ q r hn hr ih =>
    by_cases hx : eval x r = 0
    · have hd : r ∣ p := dvd_of_germ hr hx (h.mono fun y hy he => by rw [← hy, map_mul, he, zero_mul, zero_mul])
      obtain ⟨s, rfl⟩ := hd
      have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => eval z q * f z - eval z s) y :=
        hf.mono fun _ hy => (q.continuous_eval.continuousAt.mul hy).sub s.continuous_eval.continuousAt
      have hz := cancel_germ hr.ne_zero hc (h.mono fun y hy => by
        rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul, hy, sub_self])
      obtain ⟨a, b, hb, he⟩ := ih hn hf (hz.mono fun _ hy => sub_eq_zero.mp hy)
      exact ⟨a, b, hb, by rw [mul_assoc, he, ← mul_assoc]⟩
    have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => eval z r * f z) y :=
      hf.mono fun _ hy => r.continuous_eval.continuousAt.mul hy
    obtain ⟨a, b, hb, he⟩ := ih hn hc (h.mono fun y hy => by rw [← mul_assoc, mul_comm _ (eval y r), ← map_mul, hy])
    exact ⟨a, r * b, by rw [map_mul]; exact mul_ne_zero hx hb, by rw [mul_assoc, he, mul_left_comm]⟩

variable (K : IntermediateField ℚ ℂ)
local notation "κ" => algebraMap K ℂ
local notation "S" => MvPolynomial (Fin d) K

/-- Simultaneous version of `RationalLocus.exists_components`, over K. -/
private theorem components (B : Fin 2 → Pol d) :
    ∃ (m : ℕ) (v : Fin m → ℂ) (A : Fin 2 → Fin m → S), LinearIndependent K v ∧
      ∀ i y, eval y (B i) = ∑ j, eval₂ κ y (A i j) * v j := by
  classical
  let H := Submodule.span K (Set.range (fun t : Σ i, ↥(B i).support => (B t.1).coeff t.2.val))
  haveI : FiniteDimensional K H := Module.Finite.span_of_finite K (finite_range _)
  let b := Module.finBasis K H
  let v := H.subtype ∘ b
  let u := fun i (e : (B i).support) => (⟨(B i).coeff e.val, Submodule.subset_span ⟨⟨i, e⟩, rfl⟩⟩ : H)
  let A := fun i j => ∑ e : (B i).support, monomial e.val (b.repr (u i e) j)
  refine ⟨_, v, A, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective), fun i y => ?_⟩
  have he (e : (B i).support) : ∑ j, κ (b.repr (u i e) j) * v j = (B i).coeff e.val := by
    have ht := congrArg H.subtype (b.sum_repr (u i e))
    simpa only [map_sum, map_smul, Algebra.smul_def, v, Function.comp_apply, Submodule.subtype_apply] using ht
  have h : B i = ∑ e : (B i).support, monomial e.val ((B i).coeff e.val) :=
    (B i).as_sum.trans (Finset.sum_coe_sort (B i).support (fun e => monomial e ((B i).coeff e))).symm
  conv_lhs => rw [h, map_sum]
  simp only [A, eval₂_sum, Finset.sum_mul, eval₂_monomial, eval_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← he, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

private theorem descend_fraction {p q : S} {a b : Pol d} (hb : eval x b ≠ 0)
    (h : map κ q * a = map κ p * b) :
    ∃ A B : S, eval₂ κ x B ≠ 0 ∧ q * A = p * B := by
  classical
  obtain ⟨m, v, C, hv, he⟩ := components K ![a, b]
  have ha y : eval y a = ∑ j, eval₂ κ y (C 0 j) * v j := he 0 y
  have hc y : eval y b = ∑ j, eval₂ κ y (C 1 j) * v j := he 1 y
  obtain ⟨j, hj⟩ : ∃ j, eval₂ κ x (C 1 j) ≠ 0 := by
    by_contra! hn
    exact hb (by rw [hc]; simp [hn])
  refine ⟨C 0 j, C 1 j, hj, MvPolynomial.funext fun y => ?_⟩
  have hh := congrArg (eval (κ ∘ y)) h
  simp only [map_mul, eval_map, ha, hc, ← eval₂_comp, Finset.mul_sum, ← mul_assoc] at hh
  have hz : ∑ i, (eval y (q * C 0 i) - eval y (p * C 1 i)) • v i = 0 := by
    simp only [Algebra.smul_def, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, hh, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hz j)

/-- A denominator nonvanishing at x can be chosen over the coefficient
field, even if x is transcendental over it. -/
theorem exists_regular_fraction {p q : S} (hq : q ≠ 0) (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : ∀ᶠ y in 𝓝 x, eval₂ κ y q * f y = eval₂ κ y p) :
    ∃ a b : S, eval₂ κ x b ≠ 0 ∧ q * a = p * b ∧
      ∀ᶠ y in 𝓝 x, f y = eval₂ κ y a / eval₂ κ y b := by
  have hn : map κ q ≠ 0 := by
    rw [← map_zero (MvPolynomial.map κ)]
    exact (MvPolynomial.map_injective κ (algebraMap K ℂ).injective).ne hq
  simp only [eval₂_eq_eval_map] at h
  obtain ⟨a, b, hb, he⟩ := complex_fraction hn hf h
  obtain ⟨A, B, hB, hh⟩ := descend_fraction K hb he
  refine ⟨A, B, hB, hh, ?_⟩
  let Q := map κ B
  let P := map κ A
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => f z * eval z Q - eval z P) y :=
    hf.mono fun _ hy => (hy.mul Q.continuous_eval.continuousAt).sub P.continuous_eval.continuousAt
  have hz := cancel_germ hn hc (h.mono fun y hy => by
    rw [mul_sub, ← mul_assoc, hy]
    simp only [P, Q, ← map_mul, hh, sub_self])
  rw [eval₂_eq_eval_map] at hB
  filter_upwards [hz, Q.continuous_eval.continuousAt.eventually_ne hB] with y hy hn'
  simp only [eval₂_eq_eval_map]
  exact (eq_div_iff hn').mpr (sub_eq_zero.mp hy)

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Pointwise field membership and regularity on affine space

Let K be a countable subfield of the complex numbers. If an
analytic function takes values in K(y) at each nearby tuple y,
one rational expression over K works on the entire germ.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open MvPolynomial Cardinal Filter Set
open scoped Topology
noncomputable section

variable {d : ℕ} (K : IntermediateField ℚ ℂ) {x : Vec d} {f : Vec d → ℂ}
local notation "ι" => algebraMap K ℂ
local notation "P" => MvPolynomial (Fin d) K

/-- The automorphisms here fix the whole tuple pointwise. -/
theorem mem_adjoin_of_fixed {z : ℂ} (h : ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ K, σ a = a) → σ ∘ x = x → σ z = z) :
    z ∈ IntermediateField.adjoin K (range x) := by
  let J := IntermediateField.adjoin K (range x)
  change z ∈ J.restrictScalars ℚ
  apply AffineTest.mem_field_of_fixed
  intro σ hσ
  exact h σ (fun a ha => hσ a (J.algebraMap_mem ⟨a, ha⟩))
    (funext fun j => hσ _ (IntermediateField.subset_adjoin K (range x) (mem_range_self j)))

private theorem poly_analytic (q : P) (y : Vec d) :
    AnalyticAt ℂ (fun u => eval₂ ι u q) y := by
  simp only [← eval_map]
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (map ι q)

/-- Countability and the identity theorem give an equation with a
denominator that is a nonzero polynomial. It may still vanish at x. -/
theorem equation_of_pointwise [Countable K] (ha : AnalyticAt ℂ f x)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ IntermediateField.adjoin K (range y)) :
    ∃ p q : P, q ≠ 0 ∧ ∀ᶠ y in 𝓝 x, eval₂ ι y q * f y = eval₂ ι y p := by
  classical
  obtain ⟨s, hs, hW⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and h)
  let W := Metric.ball x s
  let ho : IsOpen W := Metric.isOpen_ball
  letI : Nonempty W := ⟨⟨x, Metric.mem_ball_self hs⟩⟩
  letI : BaireSpace W := ho.baireSpace
  letI : Countable P := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  let I := P × {q : P // q ≠ 0}
  let g (i : I) (y : Vec d) := eval₂ ι y i.2.val * f y - eval₂ ι y i.1
  have hg (i : I) : AnalyticOnNhd ℂ (g i) W := fun y hy =>
    ((poly_analytic K _ y).mul (hW hy).1).sub (poly_analytic K _ y)
  let T (i : I) := {y : W | g i y.val = 0}
  have hc (i : I) : IsClosed (T i) := by
    have hv : Continuous (fun y : W => g i y.val) := continuous_iff_continuousAt.mpr fun y =>
      (hg i y.val y.property).continuousAt.comp_of_eq continuous_subtype_val.continuousAt rfl
    exact isClosed_eq hv continuous_const
  have he : ⋃ i, T i = Set.univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨a, b, he⟩ := (IntermediateField.mem_adjoin_range_iff K y.val (f y.val)).mp (hW y.property).2
    change f y.val = eval₂ ι y.val a / eval₂ ι y.val b at he
    by_cases hn : eval₂ ι y.val b = 0
    · apply mem_iUnion_of_mem (⟨0, 1, one_ne_zero⟩ : I)
      simp [T, g, he, hn]
    have hb : b ≠ 0 := fun hh => hn (by rw [hh, eval₂_zero])
    apply mem_iUnion_of_mem (⟨a, b, hb⟩ : I)
    exact sub_eq_zero.mpr ((mul_comm _ _).trans ((eq_div_iff hn).mp he))
  obtain ⟨i, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hc he
  have hz : g i =ᶠ[𝓝 t.val] fun _ => 0 := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq t]
    exact mem_interior_iff_mem_nhds.mp ht
  have eq := (hg i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected t.property hz
  exact ⟨i.1, i.2.val, i.2.property,
    (show ∀ᶠ y in 𝓝 x, y ∈ W from Metric.ball_mem_nhds _ hs).mono fun _ hy => sub_eq_zero.mp (eq hy)⟩

/-- The regular expression can be chosen at the given point, without
assuming algebraic independence of its coordinates. -/
theorem regular_of_fixed [Countable K] (ha : AnalyticAt ℂ f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ ∘ y = y → σ (f y) = f y) :
    ∃ a b : P, eval₂ ι x b ≠ 0 ∧ ∀ᶠ y in 𝓝 x, f y = eval₂ ι y a / eval₂ ι y b := by
  obtain ⟨p, q, hq, he⟩ := equation_of_pointwise K ha (h.mono fun _ hy => mem_adjoin_of_fixed K hy)
  obtain ⟨a, b, hb, _, hr⟩ := exists_regular_fraction K hq (ha.eventually_analyticAt.mono fun _ hy => hy.continuousAt) he
  exact ⟨a, b, hb, hr⟩

/-- In an offset parameter u, field automorphisms must fix the
absolute point x+u, which may have transcendental coordinates. -/
theorem regular_offset (ha : AnalyticAt ℂ f 0)
    (h : ∀ᶠ u in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ (x + u) = x + u → σ (f u) = f u) :
    RegularOverAlgebraics (fun u => x + u) f := by
  let L := algebraicClosure ℚ ℂ
  haveI : Countable L := ((Algebraic.countable ℚ ℂ).mono
    (show (L : Set ℂ) ⊆ {z | IsAlgebraic ℚ z} from fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  have hh : AnalyticAt ℂ (fun u => f (u-x)) x :=
    ha.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self x)
  have ht : Tendsto (fun u : Vec d => u-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun u : Vec d => u-x) from continuous_id.sub continuous_const).tendsto x
  have hf : ∀ᶠ y in 𝓝 x, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ L, σ a = a) → σ ∘ y = y → σ (f (y-x)) = f (y-x) := by
    filter_upwards [ht.eventually h] with y hy σ hσ he
    let τ : ArithmeticAut := { toRingEquiv := σ, commutes' := fun a => hσ a.val a.property }
    rw [add_sub_cancel] at hy
    exact hy τ he
  obtain ⟨a, b, hb, he⟩ := regular_of_fixed L hh hf
  have hg : Tendsto (fun u : Vec d => x+u) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto 0
  refine RegularOverAlgebraics.of_ratio (continuous_const_add x).continuousAt (p := a) (q := b) (by simpa using hb) ?_
  filter_upwards [hg.eventually he] with u hu
  simpa only [add_sub_cancel_left] using hu

end
end ZilberPink.Coordinates.FlagJets.Recenter
