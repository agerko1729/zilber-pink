import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FinCases
import ZilberPink.BoundaryMatch.Disk
import ZilberPink.PlaneCurves.Separation

/-!
# Hecke correspondences near two CM centers
-/

/-!
## The lowest weighted terms of a polynomial along two analytic germs

Translate the germs by their algebraic center values. Write their displacements as
`(t*s)^m u(s)` and `(t*s)^n v(s)` with `u(0)=1` and `v(0)≠0`, choosing a complex
`m`-th root `t` of the first leading coefficient. In an equation along `(s, b*s)`,
factor out `(t*s)^d`, where `d` is the least weight `m*i+n*j` in the support.
At zero the remaining terms form a polynomial in `v(0)*b^n`. At fixed weight,
the second exponent `j` determines `i`, so this polynomial is nonzero.

An identity at a fixed nonzero algebraic dilation forces `v(0)` to be algebraic.
For a second equation the residual at zero is thus a nonzero algebraic polynomial
in `b`. After removing each phase `b^(n*j)`, the corresponding term is differentiable
at zero in the pair `(s, b*s)`. This gives a linear error bound uniform in `‖b‖=1`.
-/

namespace ZilberPink.Legendre.CM.Disk

open Filter Topology
noncomputable section

private abbrev Coeff := ↥(algebraicClosure ℚ ℂ)
private abbrev CurvePoly := MvPolynomial (Fin 2) Coeff
private abbrev Index := Fin 2 →₀ ℕ

private def weight (m n : ℕ) (k : Index) := m * k 0 + n * k 1

private def lowest (F : CurvePoly) (m n d : ℕ) : Finset Index :=
  F.support.filter (fun k => weight m n k = d)

private def initial (F : CurvePoly) (m n d e : ℕ) (q : Coeff) : Polynomial Coeff :=
  ∑ k ∈ lowest F m n d, Polynomial.monomial (e * k 1) (F.coeff k * q ^ k 1)

private theorem initial_ne (F : CurvePoly) {m n d e : ℕ} {q : Coeff}
    (hm : 0 < m) (he : 0 < e) (hq : q ≠ 0) (hd : (lowest F m n d).Nonempty) :
    initial F m n d e q ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := hd
  have hj' := Finset.mem_filter.mp hj
  have hk (k : Index) (h : k ∈ lowest F m n d) (hkj : k ≠ j) : e * k 1 ≠ e * j 1 := by
    intro hh
    have h1 : k 1 = j 1 := mul_left_cancel₀ he.ne' hh
    have hw := (Finset.mem_filter.mp h).2.trans hj'.2.symm
    unfold weight at hw
    rw [h1] at hw
    have h0 : k 0 = j 0 := mul_left_cancel₀ hm.ne' (add_right_cancel hw)
    apply hkj
    ext i
    fin_cases i <;> assumption
  have h : (initial F m n d e q).coeff (e * j 1) = F.coeff j * q ^ j 1 := by
    unfold initial
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k h hkj
      rw [Polynomial.coeff_monomial, if_neg (hk k h hkj)]
    · exact fun hh => (hh hj).elim
  intro hh
  rw [hh, Polynomial.coeff_zero] at h
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hj'.1) (pow_ne_zero _ hq) h.symm

private theorem initial_eval (F : CurvePoly) (m n d e : ℕ) (q : Coeff) (b : ℂ) :
    Polynomial.aeval b (initial F m n d e q) =
      ∑ k ∈ lowest F m n d, (↑(F.coeff k) : ℂ) * ((q : ℂ) * b ^ e) ^ k 1 := by
  simp only [initial, map_sum, Polynomial.aeval_monomial, map_mul, map_pow, pow_mul, mul_pow,
    mul_assoc]
  rfl

private theorem weights {F : CurvePoly} (hF : F ≠ 0) (m n : ℕ) :
    ∃ d, (lowest F m n d).Nonempty ∧ ∀ k ∈ F.support, d ≤ weight m n k := by
  obtain ⟨k, hk, h⟩ := F.support.exists_min_image (weight m n)
    (MvPolynomial.support_nonempty.mpr hF)
  exact ⟨weight m n k, ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩, h⟩

private theorem extract_unit {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ¬ ∀ᶠ s in 𝓝 0, f s = f 0) :
    ∃ (m : ℕ) (u : ℂ → ℂ), 0 < m ∧ DifferentiableAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, f s - f 0 = s ^ m * u s := by
  have hd : AnalyticAt ℂ (fun s => f s - f 0) 0 := hf.sub analyticAt_const
  obtain ⟨m, u, hu, hu', he⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using h)
  simp only [sub_zero, smul_eq_mul] at he
  refine ⟨m, u, ?_, hu.differentiableAt, hu', he⟩
  by_contra! hn
  have h0 := he.self_of_nhds
  simp [Nat.eq_zero_of_le_zero hn] at h0
  exact hu' h0.symm

private def translate (a : Fin 2 → Coeff) : CurvePoly →ₐ[Coeff] CurvePoly :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))

private theorem translate_ne (a : Fin 2 → Coeff) {F : CurvePoly} (hF : F ≠ 0) :
    translate a F ≠ 0 := by
  have hi : (translate (-a)).comp (translate a) = AlgHom.id Coeff CurvePoly := by
    ext i
    simp [translate]
  intro h
  have he := DFunLike.congr_fun hi F
  rw [AlgHom.comp_apply, h, map_zero] at he
  exact hF he.symm

private theorem translate_eval (a a' : Coeff) (F : CurvePoly) (x y : ℂ) :
    MvPolynomial.aeval ![x - (a : ℂ), y - (a' : ℂ)] (translate ![a, a'] F) =
      MvPolynomial.aeval ![x, y] F := by
  have hi : (MvPolynomial.aeval ![x - (a : ℂ), y - (a' : ℂ)]).comp (translate ![a, a']) =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [translate]
  exact DFunLike.congr_fun hi F

private def term (F : CurvePoly) (m n d : ℕ) (t : ℂ) (u v : ℂ → ℂ)
    (k : Index) (z : ℂ × ℂ) : ℂ :=
  (↑(F.coeff k) : ℂ) * (t * z.1) ^ (weight m n k - d) * u z.1 ^ k 0 * v z.2 ^ k 1

private def residual (F : CurvePoly) (m n d : ℕ) (t : ℂ) (u v : ℂ → ℂ) (s b : ℂ) : ℂ :=
  ∑ k ∈ F.support, term F m n d t u v k (s, b * s) * b ^ (n * k 1)

private theorem residual_eq (F : CurvePoly) (m n d : ℕ) (t : ℂ) (u v : ℂ → ℂ) (s b : ℂ)
    (hd : ∀ k ∈ F.support, d ≤ weight m n k) :
    (t * s) ^ d * residual F m n d t u v s b =
      MvPolynomial.aeval ![(t * s) ^ m * u s, (t * (b * s)) ^ n * v (b * s)] F := by
  unfold residual
  rw [Finset.mul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro k hk
  rw [Fin.prod_univ_two]
  change (t * s) ^ d * ((↑(F.coeff k) : ℂ) * (t * s) ^ (weight m n k - d) * u s ^ k 0 *
    v (b * s) ^ k 1 * b ^ (n * k 1)) = (↑(F.coeff k) : ℂ) *
      (((t * s) ^ m * u s) ^ k 0 * ((t * (b * s)) ^ n * v (b * s)) ^ k 1)
  have hw : (t * s) ^ d * (t * s) ^ (weight m n k - d) =
      ((t * s) ^ m) ^ k 0 * ((t * s) ^ n) ^ k 1 := by
    rw [← pow_add, Nat.add_sub_of_le (hd k hk), weight, pow_add, pow_mul, pow_mul]
  rw [show t * (b * s) = (t * s) * b by ring, pow_mul]
  linear_combination (↑(F.coeff k) : ℂ) * u s ^ k 0 * v (b * s) ^ k 1 * (b ^ n) ^ k 1 * hw

private theorem residual_zero (F : CurvePoly) (m n d : ℕ) (t : ℂ) (u v : ℂ → ℂ) (b : ℂ)
    (hu : u 0 = 1) (hd : ∀ k ∈ F.support, d ≤ weight m n k) :
    residual F m n d t u v 0 b =
      ∑ k ∈ lowest F m n d, (↑(F.coeff k) : ℂ) * (v 0 * b ^ n) ^ k 1 := by
  rw [residual, lowest, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : weight m n k = d
  · simp [term, h, hu, pow_mul, mul_pow, mul_assoc]
  have h' : weight m n k - d ≠ 0 := by
    have := hd k hk
    omega
  simp [term, h, h']

private theorem term_diff (F : CurvePoly) (m n d : ℕ) (t : ℂ) {u v : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0) (k : Index) :
    DifferentiableAt ℂ (term F m n d t u v k) 0 := by
  unfold term
  fun_prop

private theorem paired {p : ℂ × ℂ → Prop} (hp : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ s in 𝓝 0, ∀ b : ℂ, ‖b‖ = 1 → p (s, b * s) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hp
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩
  intro s hs b hb
  apply h
  simpa [Prod.norm_def, norm_mul, hb] using hs

private theorem residual_bound (F : CurvePoly) (m n d : ℕ) (t : ℂ) {u v : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ s in 𝓝 0, ∀ b : ℂ, ‖b‖ = 1 →
      ‖residual F m n d t u v s b - residual F m n d t u v 0 b‖ ≤ L * ‖s‖ := by
  let T := term F m n d t u v
  have hi (k : Index) : ∃ l : ℝ, ∀ᶠ z in 𝓝 0, ‖T k z - T k 0‖ ≤ l * ‖z‖ := by
    simpa only [sub_zero] using (term_diff F m n d t hu hv k).isBigO_sub.bound
  choose l hl using hi
  have h : ∀ᶠ z in 𝓝 0, ∀ k ∈ F.support, ‖T k z - T k 0‖ ≤ l k * ‖z‖ :=
    (eventually_all_finset _).mpr (fun k _ => hl k)
  let K := ∑ k ∈ F.support, l k
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  filter_upwards [paired h] with s hs b hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 K) (norm_nonneg s))
  simp only [residual, mul_zero, ← Finset.sum_sub_distrib, ← sub_mul]
  apply (norm_sum_le _ _).trans
  rw [show K * ‖s‖ = ∑ k ∈ F.support, l k * ‖s‖ from Finset.sum_mul ..]
  apply Finset.sum_le_sum
  intro k hk
  change ‖(T k (s, b * s) - T k 0) * b ^ (n * k 1)‖ ≤ _
  simpa [Prod.norm_def, norm_mul, norm_pow, hb] using hs b hb k hk

private theorem algebraic_unit {G : CurvePoly} (hG : G ≠ 0) {m n : ℕ} (hm : 0 < m)
    {t : ℂ} (ht : t ≠ 0) {u v : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0) (hu0 : u 0 = 1)
    {c : ℂ} (hc : c ≠ 0) (ac : IsAlgebraic ℚ c)
    (h : ∀ᶠ s in 𝓝 0,
      MvPolynomial.aeval ![(t * s) ^ m * u s, (t * (c * s)) ^ n * v (c * s)] G = 0) :
    v 0 ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨d, hd, hd'⟩ := weights hG m n
  let R := fun s => residual G m n d t u v s c
  have hR : ContinuousAt R 0 := by
    have hT (k : Index) : ContinuousAt (term G m n d t u v k) (0, c * 0) := by
      rw [mul_zero]
      exact (term_diff G m n d t hu hv k).continuousAt
    unfold R residual
    fun_prop
  have hne : R =ᶠ[𝓝[≠] 0] (fun _ => 0) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs he
    rw [← residual_eq G m n d t u v s c hd'] at hs
    exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (mul_ne_zero ht he))
  have hr : R 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hR.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hne
  have hq : IsAlgebraic Coeff (v 0 * c ^ n) := by
    refine ⟨initial G m n d 1 1, initial_ne G hm zero_lt_one one_ne_zero hd, ?_⟩
    rw [initial_eval]
    rw [show R 0 = _ from residual_zero G m n d t u v c hu0 hd'] at hr
    simpa using hr
  let K := algebraicClosure ℚ ℂ
  have hq' : v 0 * c ^ n ∈ K := by
    apply mem_algebraicClosure_iff.mpr
    by_contra hh
    exact Transcendental.algebraicClosure hh hq
  have := K.div_mem hq' (pow_mem (mem_algebraicClosure_iff.mpr ac) n)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero n hc)] at this

private theorem normalized_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {t : ℂ} (ht : t ≠ 0) {u v : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0) (hu0 : u 0 = 1)
    (hv0 : v 0 ≠ 0) (av : v 0 ∈ algebraicClosure ℚ ℂ) {F : CurvePoly} (hF : F ≠ 0) :
    ∃ (P : Polynomial Coeff) (L : ℝ), P ≠ 0 ∧ 0 < L ∧ ∀ᶠ s in 𝓝 0, s ≠ 0 →
      ∀ b : ℂ, ‖b‖ = 1 →
        MvPolynomial.aeval ![(t * s) ^ m * u s, (t * (b * s)) ^ n * v (b * s)] F = 0 →
        ‖Polynomial.aeval b P‖ ≤ L * ‖s‖ := by
  obtain ⟨d, hd, hd'⟩ := weights hF m n
  let q : Coeff := ⟨v 0, av⟩
  have hq : q ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  obtain ⟨L, hL, h⟩ := residual_bound F m n d t hu hv
  refine ⟨initial F m n d n q, L, initial_ne F hm hn hq hd, hL, ?_⟩
  filter_upwards [h] with s hs hs' b hb he
  rw [← residual_eq F m n d t u v s b hd'] at he
  have hr := (mul_eq_zero.mp he).resolve_left (pow_ne_zero d (mul_ne_zero ht hs'))
  specialize hs b hb
  rw [hr, zero_sub, norm_neg, residual_zero F m n d t u v b hu0 hd'] at hs
  rw [initial_eval]
  exact hs

private theorem rescale {f w : ℂ → ℂ} {m : ℕ} {t : ℂ} (ht : t ≠ 0)
    (h : ∀ᶠ s in 𝓝 0, f s - f 0 = s ^ m * w s) :
    ∀ᶠ s in 𝓝 0, (t * s) ^ m * (w s / t ^ m) = f s - f 0 := by
  filter_upwards [h] with s hs
  rw [hs, mul_pow]
  field_simp

/-- A single algebraic relation along a fixed nonzero algebraic dilation controls
the possible unit dilations near zero for every nonzero algebraic plane equation. -/
theorem leading_bound {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf' : ¬ ∀ᶠ s in 𝓝 0, f s = f 0) (hg' : ¬ ∀ᶠ s in 𝓝 0, g s = g 0)
    (af : IsAlgebraic ℚ (f 0)) (ag : IsAlgebraic ℚ (g 0))
    {c : ℂ} (hc : c ≠ 0) (ac : IsAlgebraic ℚ c) {G : CurvePoly} (hG : G ≠ 0)
    (h : ∀ᶠ s in 𝓝 0, MvPolynomial.aeval ![f s, g (c * s)] G = 0)
    {F : CurvePoly} (hF : F ≠ 0) :
    ∃ (P : Polynomial Coeff) (L : ℝ), P ≠ 0 ∧ 0 < L ∧ ∀ᶠ s in 𝓝 0, s ≠ 0 →
      ∀ b : ℂ, ‖b‖ = 1 → MvPolynomial.aeval ![f s, g (b * s)] F = 0 →
        ‖Polynomial.aeval b P‖ ≤ L * ‖s‖ := by
  obtain ⟨m, w, hm, hw, hw0, hfw⟩ := extract_unit hf hf'
  obtain ⟨n, z, hn, hz, hz0, hgz⟩ := extract_unit hg hg'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (w 0) hm
  have ht' : t ≠ 0 := by
    rintro rfl
    exact hw0 (ht.symm.trans (zero_pow hm.ne'))
  let u := fun s => w s / t ^ m
  let v := fun s => z s / t ^ n
  have hu : DifferentiableAt ℂ u 0 := hw.div_const _
  have hv : DifferentiableAt ℂ v 0 := hz.div_const _
  have hu0 : u 0 = 1 := by simp [u, ht, hw0]
  have hv0 : v 0 ≠ 0 := div_ne_zero hz0 (pow_ne_zero _ ht')
  let a : Coeff := ⟨f 0, mem_algebraicClosure_iff.mpr af⟩
  let a' : Coeff := ⟨g 0, mem_algebraicClosure_iff.mpr ag⟩
  have he : ∀ᶠ s in 𝓝 0, (t * s) ^ m * u s = f s - (a : ℂ) := rescale ht' hfw
  have he' : ∀ᶠ s in 𝓝 0, (t * s) ^ n * v s = g s - (a' : ℂ) := rescale ht' hgz
  have av : v 0 ∈ algebraicClosure ℚ ℂ := by
    apply algebraic_unit (translate_ne ![a, a'] hG) hm (n := n) ht' hu hv hu0 hc ac
    have htend : Tendsto (fun s => c * s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun s => c * s)).tendsto 0
    filter_upwards [h, he, htend.eventually he'] with s hs h₁ h₂
    rw [h₁, h₂, translate_eval, hs]
  obtain ⟨P, L, hP, hL, hb⟩ := normalized_bound hm hn ht' hu hv hu0 hv0 av (translate_ne ![a, a'] hF)
  have hsnd : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
  refine ⟨P, L, hP, hL, ?_⟩
  filter_upwards [hb, he, paired (hsnd.eventually he')] with s h₁ h₂ h₃ hs b hb' h₄
  apply h₁ hs b hb'
  rw [h₂, h₃ b hb', translate_eval, h₄]

end
end ZilberPink.Legendre.CM.Disk

/-!
## Hecke branches through prescribed CM periods
-/

namespace ZilberPink.Legendre.CM.Disk

open Filter Set Coordinates.UpperCharts Node.HeckeTarget
open scoped Topology
open private IsogenyHeight.test from ZilberPink.ComparisonMovingPattern
noncomputable section
variable {A B : MatZ} {z w p : ℂ}

theorem correspondence_equation {N : ℕ} (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin 2) Coeff, G ≠ 0 ∧
      ∀ {x y : ℂ}, Correspondence N x y → MvPolynomial.aeval ![x, y] G = 0 := by
  obtain ⟨f, hf⟩ := IsogenyHeight.test N hN
  let S := {v : Fin 2 → ℂ | Correspondence N (v 0) (v 1)}
  have hn : f ≠ 0 := by
    rintro rfl
    have h : S ∈ 𝓝 0 := Eventually.of_forall fun v => (hf v).mpr (map_zero _)
    exact IsogenyHeight.thin_of_correspondence hN (fun _ hx => hx) 0 h
  have hi : PrimeChart.ArithmeticProjection.Invariant S := fun σ _ h =>
    Correspondence.map h hN σ.toRingEquiv
  obtain ⟨g, hg, hn', he⟩ := hi.nonzero_equation hn (fun v hv => (hf v).mp hv)
  obtain ⟨G, rfl⟩ := Chow.exists_algebraic_lift hg
  refine ⟨G, fun e => hn' (by rw [e, map_zero]), fun {x y} h => ?_⟩
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using he ![x, y] h

theorem nonconstant_jDisk (hz : 0 < z.im) : ¬ ∀ᶠ s in 𝓝 0, jDisk z s = jDisk z 0 := by
  intro hc
  obtain ⟨n, C, _, h⟩ := j_lift hz
  have ht := (tendsto_coord hz).eventually hc
  have he : ∀ᶠ x in 𝓝 (Andre.j z), x = Andre.j z := by
    filter_upwards [h _ ht] with x hx
    obtain ⟨p, he, hp, hx, _⟩ := hx
    change jDisk z (coord z p) = jDisk z 0 at he
    simpa only [jDisk, param_coord hz hp, param_zero, hx] using he
  have hv : ∀ᶠ x in 𝓝[≠] (Andre.j z), x ≠ Andre.j z := self_mem_nhdsWithin
  obtain ⟨x, hx, hn⟩ := ((he.filter_mono nhdsWithin_le_nhds).and hv).exists
  exact hn hx

theorem correspondence_disk (hz : 0 < z.im) (hA : 0 < A.det) (he : frac A z = w) :
    ∃ G : MvPolynomial (Fin 2) Coeff, G ≠ 0 ∧ ∀ᶠ s in 𝓝 0,
      MvPolynomial.aeval ![jDisk z s, jDisk w (phase A z * s)] G = 0 := by
  let N := A.det.toNat
  have hn : 0 < N := by omega
  have hd : A.det = N := by omega
  obtain ⟨G, hG, h⟩ := correspondence_equation hn
  have hp : ∀ᶠ p in 𝓝 z, 0 < p.im := Complex.continuous_im.continuousAt.tendsto.eventually (eventually_gt_nhds hz)
  refine ⟨G, hG, ?_⟩
  filter_upwards [(tendsto_parameter z).eventually hp, eventually_ne_nhds zero_ne_one] with s hs hs'
  apply h
  refine ⟨parameter z s, hs, rfl, A, hd, ?_⟩
  rw [frac_param hA hz hs he, coord_param hz (sub_ne_zero.mpr hs'.symm)]
  rfl

/-- Finitely many phases through fixed centers can be realized
using bounded determinants, simultaneously at every period. -/
theorem bounded_phases (hz : 0 < z.im) (w : ℂ) {P : Polynomial Coeff} (hP : P ≠ 0) :
    ∃ D : ℕ, ∀ A : MatZ, 0 < A.det → frac A z = w → Polynomial.aeval (phase A z) P = 0 →
      ∀ p : ℂ, 0 < p.im → ∃ n : ℕ, 0 < n ∧ n ≤ D ∧ Correspondence n (Andre.j p) (Andre.j (frac A p)) := by
  let R := {t : ℂ | Polynomial.aeval t P = 0 ∧ ∃ B : MatZ, 0 < B.det ∧ frac B z = w ∧ phase B z = t}
  have hf : R.Finite := by
    refine (Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero (f := algebraMap Coeff ℂ) hP)).subset ?_
    intro t ht
    change (P.map _).eval t = 0
    rw [Polynomial.eval_map]
    exact ht.1
  letI := hf.to_subtype
  choose B hB hBw hBt using (fun t : R => t.property.2)
  obtain ⟨D, hd⟩ := Finite.exists_le (fun t => (B t).det.toNat)
  refine ⟨D, fun A hA hw he p hp => ?_⟩
  let t : R := ⟨phase A z, he, A, hA, hw, rfl⟩
  have hb := hB t
  have hmap := frac_eq_of_phase hb hA hz hp ((hBw t).trans hw.symm) (hBt t)
  exact ⟨(B t).det.toNat, by omega, hd t, p, hp, rfl, B t, by omega, congrArg Andre.j hmap⟩

/-- On an algebraic plane curve, Hecke correspondences staying
near a pair of CM values either realize a bounded index or
remain at inverse polynomial distance from the pair. -/
theorem separated {a b : ℂ} (ha : a ∈ Andre.singular) (hb : b ∈ Andre.singular)
    {F : MvPolynomial (Fin 2) Coeff} (hF : F ≠ 0) :
    ∃ (C : ℝ) (k D : ℕ), 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      MvPolynomial.aeval ![x, y] F = 0 → (∀ n, 0 < n → n ≤ D → ¬ Correspondence n x y) →
        1 ≤ C * (N:ℝ)^k * max ‖x-a‖ ‖y-b‖ := by
  by_cases hr : IncidenceCount.relatedJ a b
  swap
  · obtain ⟨C, k, hC, h⟩ := separated_cm ha hb hr
    exact ⟨C, k, 0, hC, fun hn he _ _ => h hn he⟩
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := ha
  obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := hb
  obtain ⟨n, hn, h⟩ := hr
  obtain ⟨B, hB, he⟩ := (correspondence_iff_frac hn hz hw).mp h
  have hB' : 0 < B.det := hB.symm ▸ Int.natCast_pos.mpr hn
  obtain ⟨G, hG, hg⟩ := correspondence_disk hz hB' he
  have hc : phase B z ≠ 0 := norm_ne_zero_iff.mp ((phase_norm hB' hz).trans_ne one_ne_zero)
  have az : IsAlgebraic ℚ (jDisk z 0) := by
    rw [jDisk_zero]
    exact PoleLimits.singular_alg ⟨z, ⟨hz, hz'⟩, rfl⟩
  have aw : IsAlgebraic ℚ (jDisk w 0) := by
    rw [jDisk_zero]
    exact PoleLimits.singular_alg ⟨w, ⟨hw, hw'⟩, rfl⟩
  obtain ⟨P, L, hP, hL, hl⟩ := leading_bound (analytic_jDisk hz) (analytic_jDisk hw)
    (nonconstant_jDisk hz) (nonconstant_jDisk hw) az aw hc (phase_alg hz' B) hG hg hF
  obtain ⟨D, hd⟩ := bounded_phases hz w hP
  obtain ⟨C, k, hC, hc⟩ := phase_bound hz hw hz' P
  let Q := fun (_ : ℕ) (x y : ℂ) => MvPolynomial.aeval ![x, y] F = 0 ∧
    ∀ m, 0 < m → m ≤ max D n → ¬ Correspondence m x y
  have hq : ∃ (T : ℝ) (d : ℕ), 0 < T ∧ ∀ᶠ p in 𝓝 z, ∀ (A : MatZ) (N : ℕ),
      0 < N → A.det = N → frac A z = w → Q N (Andre.j p) (Andre.j (frac A p)) →
        1 ≤ T * (N:ℝ)^d * ‖p-z‖ := by
    refine ⟨C*L*z.im⁻¹, k, by positivity, ?_⟩
    have hp : ∀ᶠ p in 𝓝 z, 0 < p.im := Complex.continuous_im.continuousAt.tendsto.eventually (eventually_gt_nhds hz)
    filter_upwards [hp, (tendsto_coord hz).eventually hl] with p hp hl
    intro A N hN hA ha hq
    have ha' : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
    have hx : coord z p ≠ 0 := by
      intro e
      have e' : z = p := by simpa only [e, param_zero] using param_coord hz hp
      subst p
      rw [ha] at hq
      exact hq.2 n hn (le_max_right ..) h
    have hne : Polynomial.aeval (phase A z) P ≠ 0 := by
      intro e
      obtain ⟨d, he, he', hm⟩ := hd A ha' ha e p hp
      exact hq.2 d he (he'.trans (le_max_left ..)) hm
    have hbound := hl hx (phase A z) (phase_norm ha' hz) (by
      rw [jDisk, jDisk, param_coord hz hp, ← frac_param ha' hz hp ha]
      exact hq.1)
    calc
      _ ≤ C * (N:ℝ)^k * ‖Polynomial.aeval (phase A z) P‖ := hc A N hN hA ha hne
      _ ≤ C * (N:ℝ)^k * (L * (z.im⁻¹ * ‖p-z‖)) := by
        exact mul_le_mul_of_nonneg_left
          (hbound.trans (mul_le_mul_of_nonneg_left (coord_bound hz hp) hL.le)) (by positivity)
      _ = _ := by ring
  obtain ⟨T, d, hT, ht⟩ := separated_cm_of_center hz hw hz' hw' Q hq
  exact ⟨T, d, max D n, hT, fun hN he ha hb => ht hN he ⟨ha, hb⟩⟩

end
end ZilberPink.Legendre.CM.Disk
