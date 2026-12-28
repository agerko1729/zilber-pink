import ZilberPink.BoundaryMatch.CuspJets
import ZilberPink.ComparisonMovingPattern
import ZilberPink.RationalEquations

/-!
# Cusp germs on an arithmetic curve
-/

/-!
## A lower bound for a cusp logarithm on an arithmetic curve

Move the second inverse invariant analytically onto the fixed
correspondence. A rational polynomial separating the original pair
from that correspondence is bounded by the displacement. Its
nonzero values satisfy an algebraic power bound on the curve.
-/

namespace ZilberPink.Legendre.CM.TripleCusp

open Set Filter Topology Coordinates PoleLimits Node Node.HeckeTarget TwoPoles
open private IsogenyHeight.test from ZilberPink.ComparisonMovingPattern
open private TwoPoles.lifts TwoPoles.nome_eq TwoPoles.nome_sub from ZilberPink.BoundaryMatch.CuspLog
open private TwoPoles.affine_match from ZilberPink.BoundaryMatch.CuspGap
noncomputable section

open MvPolynomial in
private theorem inverse_tests {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset (MvPolynomial (Fin 2) ℚ), ∀ {x y : ℂ}, x ≠ 0 → y ≠ 0 →
      (Correspondence N x⁻¹ y⁻¹ ↔ ∀ P ∈ S, aeval ![x, y] P = 0) := by
  obtain ⟨p, hp⟩ := IsogenyHeight.test N hN
  let D := {z : Fin 2 → ℂ | ∀ i, z i ≠ 0}
  let Z := {z ∈ D | Correspondence N (z 0)⁻¹ (z 1)⁻¹}
  obtain ⟨P, Q, hq⟩ := ProjectiveModel.ratio_of_polynomial D id (fun z i => (z i)⁻¹)
    (fun i => ⟨1, X i, fun z hz => by simpa using hz i⟩) p
  have he : Z = {z | z ∈ D ∧ ∀ r ∈ ({P} : Set _), eval (id z) r = 0} := by
    ext z
    simp only [Z, mem_setOf_eq, mem_singleton_iff, forall_eq]
    refine and_congr_right fun hz => ?_
    obtain ⟨hn, hh⟩ := hq z hz
    rw [hp (fun i => (z i)⁻¹), hh, div_eq_zero_iff]
    exact or_iff_left hn
  have hi (σ : ℂ ≃+* ℂ) (z : Fin 2 → ℂ) (hz : z ∈ Z) : σ ∘ id z ∈ id '' Z := by
    refine ⟨σ ∘ z, ⟨fun i => (map_ne_zero σ).mpr (hz.1 i), ?_⟩, rfl⟩
    simpa only [Function.comp_apply, map_inv₀] using hz.2.map hN σ
  obtain ⟨S, _, hS⟩ := RationalEquations.exists_finite_equations hi he
  refine ⟨S, fun {x y} hx hy => ?_⟩
  have hh : ![x, y] ∈ D := by intro i; fin_cases i <;> assumption
  have h := Set.ext_iff.mp hS ![x, y]
  simpa only [Z, mem_setOf_eq, hh, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
    id_eq, aeval_def] using h

variable {I : Type} {U : Ultrafilter I} {X Y : I → ℂ} {m n : ℕ}

private theorem separate {N : ℕ} (hN : 0 < N) (hx : ∀ᶠ i in (U : Filter I), X i ≠ 0)
    (hy : ∀ᶠ i in (U : Filter I), Y i ≠ 0) (he : ∀ᶠ i in (U : Filter I), ¬Correspondence N (X i) (Y i)) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      (∀ {x y : ℂ}, x ≠ 0 → y ≠ 0 → Correspondence N x⁻¹ y⁻¹ → MvPolynomial.aeval ![x, y] P = 0) ∧
      ∀ᶠ i in (U : Filter I), MvPolynomial.aeval ![(X i)⁻¹, (Y i)⁻¹] P ≠ 0 := by
  obtain ⟨S, hS⟩ := inverse_tests hN
  have h : ∀ᶠ i in (U : Filter I), ∃ P : S, MvPolynomial.aeval ![(X i)⁻¹, (Y i)⁻¹] P.val ≠ 0 := by
    filter_upwards [hx, hy, he] with i hi hj he
    by_contra! hn
    apply he
    simpa only [inv_inv] using ((hS (inv_ne_zero hi) (inv_ne_zero hj)).mpr (fun P hP => hn ⟨P, hP⟩))
  obtain ⟨P, hP⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨P, fun hx hy h => (hS hx hy).mp h P P.2, hP⟩

private theorem nome_match {w v : ℂ} (hw : 0 < w.im) (hn : 0 < n)
    (he : q w ^ m = q v ^ n) : Correspondence (m*n) (Andre.j w) (Andre.j v) := by
  have h : q (m*w - n*v) = q 0 := by
    rw [TwoPoles.nome_sub, he, div_self (pow_ne_zero _ (q_ne _)), q_exp, mul_zero, Complex.exp_zero]
  obtain ⟨j, hj⟩ := TwoPoles.nome_eq.mp h
  exact TwoPoles.affine_match hw hn j (by rw [hj, zero_add, sub_self])

variable {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)

include ht ht₀ in
theorem cuspTerm_zero (hx : Tendsto (fun i => (X i)⁻¹) U (𝓝 0))
    (hy : Tendsto (fun i => (Y i)⁻¹) U (𝓝 0))
    (hr : Tendsto (fun i => Y i ^ n / X i ^ m - 1) U (𝓝 0)) :
    Tendsto (fun i => cuspTerm t m n (X i) (Y i)) U (𝓝 0) := by
  have hu : Tendsto (fun i => Y i ^ n / X i ^ m) U (𝓝 1) := by simpa using hr.add_const 1
  have hc : Tendsto t (𝓝 0) (𝓝 1) := by simpa only [ht₀] using ht.continuousAt.tendsto
  have he := (hu.mul ((hc.comp hx).pow m)).div ((hc.comp hy).pow n) (by simp)
  simp only [one_pow, one_mul, one_div, inv_one] at he
  have hh : ContinuousAt Complex.log (1 : ℂ) := (analyticAt_id.clog (by simp)).continuousAt
  simpa only [Complex.log_one, Function.comp_def, cuspTerm] using hh.tendsto.comp he

include ht ht₀ in
private theorem correction (n : ℕ) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧ (∀ᶠ y in 𝓝 0, F (y,0) = y) ∧
      ∀ᶠ p in 𝓝 0, F p * t (F p) = p.1 * t p.1 * Complex.exp (p.2 / n) := by
  let f := fun s => s * t s
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul ht
  have hf₀ : f 0 = 0 := zero_mul _
  have hd : deriv f 0 ≠ 0 := by
    have h := ((hasDerivAt_id (0:ℂ)).mul ht.differentiableAt.hasDerivAt).deriv
    have he : deriv f 0 = 1 := by simpa [ht₀] using h
    rw [he]; exact one_ne_zero
  obtain ⟨g, hg, hl, hr⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f 0) ∧
      (∀ᶠ s in 𝓝 0, g (f s) = s) ∧ ∀ᶠ s in 𝓝 (f 0), f (g s) = s :=
    ⟨_, hf.analyticAt_localInverse hd, hf.hasStrictDerivAt.eventually_left_inverse hd,
      hf.hasStrictDerivAt.eventually_right_inverse hd⟩
  let a := fun p : ℂ × ℂ => f p.1 * Complex.exp (p.2 / n)
  have ha : AnalyticAt ℂ a 0 := (hf.comp_of_eq analyticAt_fst rfl).mul
    (analyticAt_snd.mul analyticAt_const).cexp
  have h₀ : a 0 = f 0 := by simp [a]
  refine ⟨g ∘ a, hg.comp_of_eq ha h₀, by rw [Function.comp_apply, h₀]; exact hl.self_of_nhds, ?_, ?_⟩
  · simpa [a] using hl
  exact (h₀ ▸ ha.continuousAt.tendsto).eventually hr

include ht ht₀ in
private theorem correction_match
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*t s → Andre.j z = s⁻¹) (hn : 0 < n)
    (hx : Tendsto (fun i => (X i)⁻¹) U (𝓝 0)) (hy : Tendsto (fun i => (Y i)⁻¹) U (𝓝 0))
    (hxn : ∀ᶠ i in (U : Filter I), X i ≠ 0) (hyn : ∀ᶠ i in (U : Filter I), Y i ≠ 0)
    (hr : Tendsto (fun i => Y i ^ n / X i ^ m - 1) U (𝓝 0)) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticAt ℂ F 0 ∧ (∀ᶠ y in 𝓝 0, F (y,0) = y) ∧
      ∀ᶠ i in (U : Filter I), let z := F ((Y i)⁻¹, cuspTerm t m n (X i) (Y i))
        z ≠ 0 ∧ Correspondence (m*n) (X i) z⁻¹ := by
  let η := fun i => cuspTerm t m n (X i) (Y i)
  obtain ⟨F, hF, hF₀, h₁, h₂⟩ := correction ht ht₀ n
  have he : Tendsto (fun i => ((Y i)⁻¹, η i)) U (𝓝 0) := hy.prodMk_nhds (cuspTerm_zero ht ht₀ hx hy hr)
  have hz : Tendsto (fun i => F ((Y i)⁻¹, η i)) U (𝓝 0) := by
    simpa only [hF₀, Function.comp_def] using hF.continuousAt.tendsto.comp he
  have hs := TwoPoles.lifts ht ht₀ hj
  have hne := ht.continuousAt.eventually_ne (show t 0 ≠ 0 by simp [ht₀])
  refine ⟨F, hF, h₁, ?_⟩
  filter_upwards [hx.eventually hs, hz.eventually hs, he.eventually h₂, hx.eventually hne,
    hy.eventually hne, hxn, hyn] with i hi hz he htx hty hx hy
  let z := F ((Y i)⁻¹, η i)
  change z * t z = (Y i)⁻¹ * t (Y i)⁻¹ * Complex.exp (η i / n) at he
  have hzn : z ≠ 0 := left_ne_zero_of_mul (he.symm ▸
    mul_ne_zero (mul_ne_zero (inv_ne_zero hy) hty) (Complex.exp_ne_zero _))
  obtain ⟨w, hw, hxw, hwi, _⟩ := hi (inv_ne_zero hx)
  obtain ⟨v, hv, hzv, _, _⟩ := hz hzn
  have hpow : q w ^ m = q v ^ n := by
    change q v = z * t z at hv
    rw [hw, hv, he, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    unfold η cuspTerm
    rw [Complex.exp_log (div_ne_zero
      (mul_ne_zero (div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hx)) (pow_ne_zero _ htx))
      (pow_ne_zero _ hty)), inv_pow, inv_pow]
    field_simp
  exact ⟨hzn, by simpa only [hxw, inv_inv, hzv] using nome_match (zero_lt_one.trans_le hwi) hn hpow⟩

private theorem equation_bound {X Y η : I → ℂ}
    (hx : Tendsto X U (𝓝 0)) (hy : Tendsto Y U (𝓝 0)) (he : Tendsto η U (𝓝 0))
    {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hz : ∀ᶠ y in 𝓝 0, F (y,0) = y)
    (P : MvPolynomial (Fin 2) ℚ) (hP : ∀ᶠ i in (U : Filter I), MvPolynomial.aeval ![X i, F (Y i, η i)] P = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (U : Filter I), ‖MvPolynomial.aeval ![X i, Y i] P‖ ≤ C * ‖η i‖ := by
  let G := fun u : ℂ × ℂ × ℂ => MvPolynomial.aeval ![u.1, F u.2] P
  have hg : AnalyticAt ℂ G 0 := by
    apply AnalyticAt.aeval_mvPolynomial _ P
    intro j; fin_cases j
    · exact analyticAt_fst
    exact hF.comp_of_eq analyticAt_snd rfl
  obtain ⟨C, W, hW, hc⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  have h₁ : Tendsto (fun i => (X i, Y i, (0:ℂ))) U (𝓝 0) :=
    hx.prodMk_nhds (hy.prodMk_nhds tendsto_const_nhds)
  have h₂ : Tendsto (fun i => (X i, Y i, η i)) U (𝓝 0) := hx.prodMk_nhds (hy.prodMk_nhds he)
  refine ⟨C, C.2, ?_⟩
  filter_upwards [h₁.eventually hW, h₂.eventually hW, hy.eventually hz, hP] with i h₁ h₂ hz hp
  simpa [G, hz, hp, Prod.dist_eq] using hc.dist_le_mul _ h₁ _ h₂

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics}
    (w : I → B.X) (σ : I → ℂ ≃+* ℂ) {f g : B.X → ℂ}

private theorem rational_relation (hf : Scalar hb f) (hg : Scalar hb g)
    (hd : sdim (whole B.X) ≤ 1) (P : MvPolynomial (Fin 2) ℚ) :
    Related U (fun i => σ i (f (w i))) (fun i => MvPolynomial.aeval ![σ i (f (w i)), σ i (g (w i))] P) := by
  let H := fun x => MvPolynomial.aeval ![f x, g x] P
  have h : Scalar hb H := by
    simpa only [H, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℚ Coeff ℂ]
      using hf.pair hg (P.map (algebraMap ℚ Coeff))
  have he (i) : σ i (H (w i)) = MvPolynomial.aeval ![σ i (f (w i)), σ i (g (w i))] P := by
    have hh : (σ i).toRingHom.toRatAlgHom ∘ ![f (w i), g (w i)] = ![σ i (f (w i)), σ i (g (w i))] := by
      funext j; fin_cases j <;> rfl
    rw [← hh]
    exact MvPolynomial.comp_aeval_apply _ (σ i).toRingHom.toRatAlgHom P
  simpa only [he] using hf.relation_at w σ h hd U

include ht ht₀ in
/-- No prescribed order of contact is needed. The normalized logarithm
is bounded below by some power of the first inverse invariant. -/
theorem cuspTerm_lower
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*t s → Andre.j z = s⁻¹)
    (hf : Scalar hb f) (hg : Scalar hb g) (fn : ∀ x, f x ≠ 0) (gn : ∀ x, g x ≠ 0)
    (hd : sdim (whole B.X) ≤ 1) (hm : 0 < m) (hn : 0 < n)
    (hx : Tendsto (fun i => (σ i (f (w i)))⁻¹) U (𝓝 0))
    (hy : Tendsto (fun i => (σ i (g (w i)))⁻¹) U (𝓝 0))
    (hr : Tendsto (fun i => σ i (g (w i)) ^ n / σ i (f (w i)) ^ m - 1) U (𝓝 0))
    (he : ∀ᶠ i in (U : Filter I), ¬Correspondence (m*n) (σ i (f (w i))) (σ i (g (w i)))) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ i in (U : Filter I),
      ‖(σ i (f (w i)))⁻¹‖^d ≤ ‖cuspTerm t m n (σ i (f (w i))) (σ i (g (w i))) / m‖ := by
  let X := fun i => σ i (f (w i))
  let Y := fun i => σ i (g (w i))
  let η := fun i => cuspTerm t m n (X i) (Y i)
  have hX : ∀ᶠ i in (U : Filter I), X i ≠ 0 := .of_forall fun i => (map_ne_zero _).mpr (fn _)
  have hY : ∀ᶠ i in (U : Filter I), Y i ≠ 0 := .of_forall fun i => (map_ne_zero _).mpr (gn _)
  obtain ⟨P, hp, hp'⟩ := separate (Nat.mul_pos hm hn) hX hY he
  obtain ⟨F, hF, hF₀, hF'⟩ := correction_match ht ht₀ hj hn hx hy hX hY hr
  let V := fun i => MvPolynomial.aeval ![(X i)⁻¹, (Y i)⁻¹] P
  have hη : Tendsto η U (𝓝 0) := cuspTerm_zero ht ht₀ hx hy hr
  have hc : ∀ᶠ i in (U : Filter I), MvPolynomial.aeval ![(X i)⁻¹, F ((Y i)⁻¹, η i)] P = 0 := by
    filter_upwards [hX, hF'] with i hi h
    exact hp (inv_ne_zero hi) h.1 (by simpa only [inv_inv] using h.2)
  obtain ⟨C, hC, hbound⟩ := equation_bound hx hy hη hF hF₀ P hc
  have hv : Tendsto V U (𝓝 0) := squeeze_zero_norm' hbound (by simpa using hη.norm.const_mul C)
  have hrel : Related U (fun i => (X i)⁻¹) V := by
    simpa only [map_inv₀] using rational_relation (U := U) w σ (hf.inv fn) (hg.inv gn) hd P
  obtain ⟨_, e, _, h⟩ := hrel.rate hv hp' hx
  have hs : Tendsto (fun i => ‖(X i)⁻¹‖ * C * (m:ℝ)) U (𝓝 0) := by
    simpa using (hx.norm.mul_const C).mul_const (m:ℝ)
  refine ⟨e+1, Nat.succ_pos _, ?_⟩
  filter_upwards [h, hbound, hs.eventually (eventually_le_nhds zero_lt_one)] with i h hb hs
  rw [sub_zero] at h
  rw [pow_succ', norm_div, Complex.norm_natCast, le_div_iff₀ (Nat.cast_pos.mpr hm)]
  calc
    _ ≤ ‖(X i)⁻¹‖ * (C * ‖η i‖) * (m:ℝ) := by gcongr; exact h.trans hb
    _ = (‖(X i)⁻¹‖ * C * (m:ℝ)) * ‖η i‖ := by ring
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hs

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## First and second ratios of cusp logarithms

A polynomial change of coordinates preserves algebraic dependence
away from a zero denominator. Truncate both logarithms far enough
that replacing them by arithmetic functions preserves the power
rates in the two consecutive quotients.
-/

namespace ZilberPink.Legendre.CM.TripleCusp

open Filter Topology Node Node.HeckeTarget PoleLimits
noncomputable section

variable {I : Type} {U : Ultrafilter I} {s x y : I → ℂ}

open MvPolynomial in
private theorem related_ratio (h : Related U y x) (hx : ∀ᶠ i in (U : Filter I), x i ≠ 0)
    {a : ℂ} (ha : IsAlgebraic ℚ a) (n : ℕ) :
    Related U (fun i => (y i - a * x i) / x i^n) x := by
  obtain ⟨P, hp, he⟩ := h
  let c : Coeff := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let q : Fin 2 → MvPolynomial (Fin 2) Coeff := ![X 0 * X 1 ^ n + C c * X 1, X 1]
  let Q := aeval q P
  have hh (u v : ℂ) (hn : v ≠ 0) : aeval ![(u-a*v)/v^n, v] Q = aeval ![u,v] P := by
    unfold Q
    rw [comp_aeval_apply]
    have hs : (fun i => aeval ![(u-a*v)/v^n, v] (q i)) = ![u,v] := by
      funext j; fin_cases j
      · simp [q, c, map_add, map_mul, map_pow, hn]
      simp [q]
    rw [hs]
  refine ⟨Q, ?_, by filter_upwards [he, hx] with i he hx; rw [hh _ _ hx]; exact he⟩
  intro hz
  have hn : (P * X 1).map (algebraMap Coeff ℂ) ≠ 0 :=
    fun h => mul_ne_zero hp (X_ne_zero _) (MvPolynomial.map_injective _ (algebraMap Coeff ℂ).injective
      (h.trans (map_zero _).symm))
  apply hn
  refine MvPolynomial.funext fun v => ?_
  rw [map_zero, eval_map, ← aeval_def, map_mul, aeval_X]
  by_cases hv : v 1 = 0
  · rw [hv, mul_zero]
  have heq : ![v 0, v 1] = v := by funext j; fin_cases j <;> rfl
  have hs := hh (v 0) (v 1) hv
  rw [heq, hz, map_zero] at hs
  rw [← hs, zero_mul]

/-- A positive power of the norm is eventually at most that of the parameter. -/
def PowerRate (U : Ultrafilter I) (s x : I → ℂ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ i in (U : Filter I), ‖x i‖^d ≤ ‖s i‖

private theorem PowerRate.trans (h : PowerRate U s x) (h' : PowerRate U x y) : PowerRate U s y := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨e, he, h'⟩ := h'
  refine ⟨e*d, Nat.mul_pos he hd, ?_⟩
  filter_upwards [h, h'] with i hi hi'
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hi' d).trans hi

theorem PowerRate.rapid {a : I → ℝ} (h : PowerRate U s x) (hs : Rapid U a (fun i => ‖s i‖)) :
    Rapid U a (fun i => ‖x i‖) := by
  obtain ⟨d, hd, h⟩ := h
  exact hs.of_power hd (.of_forall fun i => norm_nonneg _) h

private theorem power_perturb {a : ℂ} (hs : Tendsto s U (𝓝 0)) (hx : Tendsto x U (𝓝 a))
    (he : ∀ᶠ i in (U : Filter I), ‖x i - y i‖ ≤ ‖s i‖)
    (h : PowerRate U s (fun i => y i - a)) : PowerRate U s (fun i => x i - a) := by
  obtain ⟨d, hd, h⟩ := h
  have hb : Tendsto (fun i => ‖x i - a‖ * 2^d) U (𝓝 0) := by
    simpa using (hx.sub_const a).norm.mul_const (2^d)
  refine ⟨d+1, Nat.succ_pos _, ?_⟩
  filter_upwards [he, h, hs.norm.eventually (eventually_le_nhds (by norm_num : ‖(0:ℂ)‖ < 1)),
    hb.eventually (eventually_le_nhds zero_lt_one)] with i he h hsi hi
  let r := max ‖s i‖ ‖y i - a‖
  have hk : r^d ≤ ‖s i‖ := by
    rcases le_total ‖s i‖ ‖y i-a‖ with hj | hj
    · simpa [r, max_eq_right hj] using h
    rw [show r = ‖s i‖ from max_eq_left hj]
    simpa using pow_le_pow_of_le_one (norm_nonneg _) hsi (show 1 ≤ d from hd)
  have ht : ‖x i-a‖ ≤ 2*r := by
    rw [two_mul, ← sub_add_sub_cancel (x i) (y i) a]
    exact (norm_add_le ..).trans (add_le_add (he.trans (le_max_left ..)) (le_max_right ..))
  rw [pow_succ']
  calc
    _ ≤ ‖x i-a‖ * (2*r)^d := by gcongr
    _ = (‖x i-a‖ * 2^d) * r^d := by rw [mul_pow, mul_assoc]
    _ ≤ ‖s i‖ := (mul_le_of_le_one_left (by unfold r; positivity) hi).trans hk

private theorem rate_transfer {a : ℂ} (hs : Tendsto s U (𝓝 0)) (hn : ∀ᶠ i in (U : Filter I), s i ≠ 0)
    (hx : Tendsto x U (𝓝 a)) (h : Related U y s)
    (he : Tendsto (fun i => (y i - x i) / s i) U (𝓝 0)) :
    IsAlgebraic ℚ a ∧ PowerRate U s (fun i => x i - a) := by
  have hy : Tendsto y U (𝓝 a) := by
    have h₁ := (he.mul hs).add hx
    simp only [zero_mul, zero_add] at h₁
    apply h₁.congr'
    filter_upwards [hn] with i hi
    simp [hi]
  obtain ⟨ha, hh⟩ := h.rate hs hn hy
  refine ⟨ha, power_perturb hs hx ?_ hh⟩
  filter_upwards [hn, he.norm.eventually (eventually_le_nhds (by norm_num : ‖(0:ℂ)‖ < 1))] with i hi hc
  rw [norm_div, div_le_one (norm_pos_iff.mpr hi), norm_sub_rev] at hc
  exact hc

private theorem ratio_transfer {p q : I → ℂ}
    (hs : Tendsto s U (𝓝 0)) (hsn : ∀ᶠ i in (U : Filter I), s i ≠ 0)
    (hx : Tendsto x U (𝓝 0)) (hxn : ∀ᶠ i in (U : Filter I), x i ≠ 0)
    (ha : Tendsto (fun i => (p i - x i) / x i^3) U (𝓝 0))
    (hb : Tendsto (fun i => (q i - y i) / x i^3) U (𝓝 0))
    (hp : Related U p s) (hr : Related U q p) (hle : ∀ᶠ i in (U : Filter I), ‖y i‖ ≤ ‖x i‖) :
    ∃ c : ℂ, IsAlgebraic ℚ c ∧ PowerRate U s (fun i => y i / x i - c) ∧
      (Tendsto (fun i => (y i / x i - c) / x i) U (𝓝 0) →
        PowerRate U s (fun i => (y i / x i - c) / x i)) := by
  let a := fun i => (p i - x i) / x i^3
  let b := fun i => (q i - y i) / x i^3
  let A := fun i => 1 + a i * x i^2
  have hA : Tendsto A U (𝓝 1) := by simpa using (ha.mul (hx.pow 2)).const_add 1
  have hAn := hA.eventually_ne one_ne_zero
  have hpx : ∀ᶠ i in (U : Filter I), p i = x i * A i := by
    filter_upwards [hxn] with i h
    unfold A a
    field_simp
    ring
  have hqy : ∀ᶠ i in (U : Filter I), q i = y i + x i^3 * b i := by
    filter_upwards [hxn] with i h
    unfold b
    field_simp
    ring
  have hpn : ∀ᶠ i in (U : Filter I), p i ≠ 0 := by
    filter_upwards [hpx, hxn, hAn] with i he hi hj
    rw [he]; exact mul_ne_zero hi hj
  have hp₀ : Tendsto p U (𝓝 0) := by
    simpa using (hx.mul hA).congr' (hpx.mono fun _ h => h.symm)
  have hps : PowerRate U s p := by
    simpa only [PowerRate, sub_zero] using (hp.rate hs hsn hp₀).2
  have hbd : ∀ᶠ i in (U : Filter I), ‖y i / x i‖ ≤ 1 := by
    filter_upwards [hxn, hle] with i hn h
    rwa [norm_div, div_le_one (norm_pos_iff.mpr hn)]
  obtain ⟨c, hc⟩ := bounded_limit hbd
  have h₁ : Related U (fun i => q i / p i) p := by
    simpa only [zero_mul, sub_zero, pow_one] using related_ratio hr hpn isAlgebraic_zero 1
  have he : Tendsto (fun i => (q i/p i - y i/x i) / p i) U (𝓝 0) := by
    have h : Tendsto (fun i => x i * (b i - (y i / x i) * a i) / A i^2) U (𝓝 0) := by
      simpa using (hx.mul (hb.sub (hc.mul ha))).div (hA.pow 2) (by simp)
    apply h.congr'
    filter_upwards [hxn, hAn, hpx, hqy] with i hi hj he hf
    rw [he, hf]
    field_simp
    unfold A
    ring
  obtain ⟨hc', hrate⟩ := rate_transfer hp₀ hpn hc h₁ he
  refine ⟨c, hc', hps.trans hrate, fun hd => ?_⟩
  let d := fun i => (y i / x i - c) / x i
  have h₂ := related_ratio hr hpn hc' 2
  have he' : Tendsto (fun i => ((q i - c*p i) / p i^2 - d i) / p i) U (𝓝 0) := by
    have h : Tendsto (fun i => (b i - c*a i - d i * (a i*x i) * (A i+1)) / A i^3) U (𝓝 0) := by
      simpa using ((hb.sub (ha.const_mul c)).sub ((hd.mul (ha.mul hx)).mul (hA.add_const 1))).div
        (hA.pow 3) (by simp)
    apply h.congr'
    filter_upwards [hxn, hAn, hpx, hqy] with i hi hj he hf
    rw [he, hf]
    unfold d
    field_simp
    unfold A
    ring
  simpa only [sub_zero] using hps.trans (rate_transfer hp₀ hpn hd h₂ he').2

end
end ZilberPink.Legendre.CM.TripleCusp

namespace ZilberPink.Legendre.CM.PoleLimits

open Filter Topology Coordinates Node
open private Approximable Approximable.germ Approximable.add Approximable.limit Approximable.jet
  from ZilberPink.BoundaryMatch.CuspJets
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {I : Type}

/-- The unpowered form of `cuspTerm_jet`. -/
private theorem cuspTerm_linear_jet (U : Ultrafilter I) (w : I → B.X) (σ : I → ℂ ≃+* ℂ)
    {f g s : B.X → ℂ} (hf : Scalar hb f) (hg : Scalar hb g) (hs : Scalar hb s)
    (fn : ∀ x, f x ≠ 0) (gn : ∀ x, g x ≠ 0) (sn : ∀ x, s x ≠ 0) (hd : sdim (whole B.X) ≤ 1)
    (hS : Tendsto (fun i => σ i (s (w i))) (U : Filter I) (𝓝 0))
    (hX : Tendsto (fun i => (σ i (f (w i)))⁻¹) (U : Filter I) (𝓝 0))
    (hY : Tendsto (fun i => (σ i (g (w i)))⁻¹) (U : Filter I) (𝓝 0))
    {m n : ℕ} (hR : Tendsto (fun i => σ i (g (w i))^n / σ i (f (w i))^m - 1) (U : Filter I) (𝓝 0))
    {u : ℂ → ℂ} (hu : RationalGerm u) (h₀ : u 0 = 1) (k : ℕ) :
    ∃ h : B.X → ℂ, Scalar hb h ∧ ∀ᶠ i in (U : Filter I),
      ‖TwoPoles.cuspTerm u m n (σ i (f (w i))) (σ i (g (w i))) - σ i (h (w i))‖
        ≤ ‖σ i (s (w i))‖ ^ k := by
  let X := fun i => σ i (f (w i))
  let Y := fun i => σ i (g (w i))
  let S := fun i => σ i (s (w i))
  let r := fun x => g x^n / f x^m - 1
  have hr : Scalar hb r := by
    simpa [r, div_eq_mul_inv] using
      ((hg.pow n).mul ((hf.pow m).inv (fun x => pow_ne_zero _ (fn x)))).sub (hf.constant 1)
  have he (i) : σ i (r (w i)) = Y i ^ n / X i ^ m - 1 := by
    simp [r, X, Y, map_pow, map_sub, map_div₀]
  have hlim : Tendsto (fun i => σ i (r (w i))) (U : Filter I) (𝓝 0) := by
    simpa only [he] using hR
  let v := fun t : ℂ => Complex.log (t+1)
  have hv : RationalGerm v := (RationalGerm.var.add (RationalGerm.const rationalField.one_mem)).log (by simp)
  have ha : Approximable hb U w σ S (fun i => Complex.log (Y i^n / X i^m)) := by
    simpa only [v, he, sub_add_cancel] using Approximable.germ hs hr hd sn hS hlim hv (by simp [v])
  have aux {a : B.X → ℂ} (ha : Scalar hb a) (hn : ∀ x, a x ≠ 0)
      (h : Tendsto (fun i => (σ i (a (w i)))⁻¹) (U : Filter I) (𝓝 0))
      {c : ℂ} (hc : c ∈ rationalField) :
      Approximable hb U w σ S (fun i => c * Complex.log (u (σ i (a (w i)))⁻¹)) := by
    have ht : Tendsto (fun i => σ i ((a (w i))⁻¹)) (U : Filter I) (𝓝 0) := by
      simpa only [map_inv₀] using h
    have hF := (RationalGerm.const hc).mul (hu.log h₀)
    simpa only [map_inv₀] using Approximable.germ hs (ha.inv hn) hd sn hS ht hF (by simp [h₀])
  let L := fun i => Complex.log (Y i^n / X i^m) + (m:ℂ) * Complex.log (u (X i)⁻¹) +
    (-(n:ℂ)) * Complex.log (u (Y i)⁻¹)
  have hL : Approximable hb U w σ S L :=
    Approximable.add (Approximable.add ha (aux hf fn hX (natCast_mem rationalField m)) hS)
      (aux hg gn hY (rationalField.neg_mem (natCast_mem rationalField n))) hS
  have him : Tendsto (fun i => (L i).im) (U : Filter I) (𝓝 0) :=
    (Complex.continuous_im.tendsto 0).comp (Approximable.limit hL)
  have hn := hu.analytic.continuousAt.eventually_ne (show u 0 ≠ 0 by simp [h₀])
  obtain ⟨a, ha, he⟩ := Approximable.jet hL k
  refine ⟨a, ha, ?_⟩
  filter_upwards [he, hX.eventually hn, hY.eventually hn, him.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos)),
    him.eventually (gt_mem_nhds Real.pi_pos)] with i hi hx hy h₁ h₂
  have hr : Y i^n / X i^m ≠ 0 := div_ne_zero (pow_ne_zero _ ((map_ne_zero (σ i)).mpr (gn _)))
    (pow_ne_zero _ ((map_ne_zero (σ i)).mpr (fn _)))
  have hexp : Complex.exp (L i) = Y i^n / X i^m * u (X i)⁻¹ ^ m / u (Y i)⁻¹ ^ n := by
    unfold L
    rw [neg_mul, ←sub_eq_add_neg, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_log hr, Complex.exp_log hx, Complex.exp_log hy]
  change ‖TwoPoles.cuspTerm u m n (X i) (Y i) - σ i (a (w i))‖ ≤ ‖S i‖^k
  rw [TwoPoles.cuspTerm, ←hexp, Complex.log_exp h₁ h₂.le]
  exact hi

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.CM.TripleCusp

open Filter Topology Coordinates Node Node.HeckeTarget PoleLimits TwoPoles
noncomputable section

variable {I : Type} {U : Ultrafilter I} {s x y p : I → ℂ} {d : ℕ}

private theorem negligible (hx : Tendsto x U (𝓝 0)) (hn : ∀ᶠ i in (U : Filter I), x i ≠ 0)
    (hl : ∀ᶠ i in (U : Filter I), ‖s i‖^d ≤ ‖x i‖) (he : ∀ᶠ i in (U : Filter I), ‖p i - y i‖ ≤ ‖s i‖^(d*4)) :
    Tendsto (fun i => (p i - y i) / x i^3) U (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hx.norm : Tendsto (fun i => ‖x i‖) U (𝓝 0))
  filter_upwards [hn, hl, he] with i hn hl he
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) 3), ← pow_succ']
  rw [pow_mul] at he
  exact he.trans (pow_le_pow_left₀ (by positivity) hl 4)

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics}
    (w : I → B.X) (σ : I → ℂ ≃+* ℂ) {f g h : B.X → ℂ} {m n k l : ℕ} {t : ℂ → ℂ}

private theorem normalized_jet (ht : RationalGerm t) (ht₀ : t 0 = 1)
    (hf : Scalar hb f) (hg : Scalar hb g) (fn : ∀ x, f x ≠ 0) (gn : ∀ x, g x ≠ 0)
    (hd : sdim (whole B.X) ≤ 1) (hm : 0 < m)
    (hx : Tendsto (fun i => (σ i (f (w i)))⁻¹) U (𝓝 0))
    (hy : Tendsto (fun i => (σ i (g (w i)))⁻¹) U (𝓝 0))
    (hr : Tendsto (fun i => σ i (g (w i)) ^ n / σ i (f (w i)) ^ m - 1) U (𝓝 0)) (d : ℕ) :
    ∃ p : B.X → ℂ, Scalar hb p ∧ ∀ᶠ i in (U : Filter I),
      ‖σ i (p (w i)) - cuspTerm t m n (σ i (f (w i))) (σ i (g (w i))) / m‖ ≤ ‖(σ i (f (w i)))⁻¹‖^d := by
  obtain ⟨a, ha, he⟩ := PoleLimits.cuspTerm_linear_jet U w σ hf hg (hf.inv fn) fn gn (fun x => inv_ne_zero (fn x)) hd
    (by simpa only [map_inv₀] using hx) hx hy hr ht ht₀ d
  refine ⟨fun x => a x / m, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using ha.mul (hf.constant ((m : Coeff)⁻¹))
  filter_upwards [he] with i hi
  rw [map_div₀, map_natCast, ← sub_div, norm_div, norm_sub_rev, Complex.norm_natCast]
  rw [map_inv₀] at hi
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr hm)).trans hi

/-- A bounded ratio of normalized cusp logarithms has an algebraic
limit with a power rate of approach. If the next divided difference
tends to zero, it also does so with a power rate. -/
theorem cusp_jets (ht : RationalGerm t) (ht₀ : t 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*t s → Andre.j z = s⁻¹)
    (hf : Scalar hb f) (hg : Scalar hb g) (hh : Scalar hb h)
    (fn : ∀ x, f x ≠ 0) (gn : ∀ x, g x ≠ 0) (hn : ∀ x, h x ≠ 0) (hd : sdim (whole B.X) ≤ 1)
    (hm : 0 < m) (hn' : 0 < n) (hk : 0 < k)
    (hx : Tendsto (fun i => (σ i (f (w i)))⁻¹) U (𝓝 0))
    (hy : Tendsto (fun i => (σ i (g (w i)))⁻¹) U (𝓝 0))
    (hz : Tendsto (fun i => (σ i (h (w i)))⁻¹) U (𝓝 0))
    (hr : Tendsto (fun i => σ i (g (w i)) ^ n / σ i (f (w i)) ^ m - 1) U (𝓝 0))
    (hr' : Tendsto (fun i => σ i (h (w i)) ^ l / σ i (f (w i)) ^ k - 1) U (𝓝 0))
    (he : ∀ᶠ i in (U : Filter I), ¬Correspondence (m*n) (σ i (f (w i))) (σ i (g (w i)))) :
    let S := fun i => (σ i (f (w i)))⁻¹
    let A := fun i => cuspTerm t m n (σ i (f (w i))) (σ i (g (w i))) / m
    let D := fun i => cuspTerm t k l (σ i (f (w i))) (σ i (h (w i))) / k
    (∀ᶠ i in (U : Filter I), ‖D i‖ ≤ ‖A i‖) →
      ∃ c : ℂ, IsAlgebraic ℚ c ∧ PowerRate U S (fun i => D i / A i - c) ∧
        (Tendsto (fun i => (D i / A i - c) / A i) U (𝓝 0) →
          PowerRate U S (fun i => (D i / A i - c) / A i)) := by
  intro S A D hle
  have hs : ∀ᶠ i in (U : Filter I), S i ≠ 0 := .of_forall fun i => inv_ne_zero ((map_ne_zero _).mpr (fn _))
  have hA : Tendsto A U (𝓝 0) := by simpa using (cuspTerm_zero ht.analytic ht₀ hx hy hr).div_const (m:ℂ)
  obtain ⟨d, _, hl⟩ := cuspTerm_lower ht.analytic ht₀ w σ hj hf hg fn gn hd hm hn' hx hy hr he
  have han : ∀ᶠ i in (U : Filter I), A i ≠ 0 := by
    filter_upwards [hs, hl] with i hi hl
    exact norm_pos_iff.mp ((pow_pos (norm_pos_iff.mpr hi) _).trans_le hl)
  obtain ⟨p, hp, hp'⟩ := normalized_jet w σ ht ht₀ hf hg fn gn hd hm hx hy hr (d*4)
  obtain ⟨a, ha, ha'⟩ := normalized_jet w σ ht ht₀ hf hh fn hn hd hk hx hz hr' (d*4)
  have hpS : Related U (fun i => σ i (p (w i))) S := by
    simpa only [map_inv₀] using hp.relation_at w σ (hf.inv fn) hd U
  exact ratio_transfer hx hs hA han (negligible hA han hl hp') (negligible hA han hl ha')
    hpS (ha.relation_at w σ hp hd U) hle

end
end ZilberPink.Legendre.CM.TripleCusp
