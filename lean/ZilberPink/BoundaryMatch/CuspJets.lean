import ZilberPink.BoundaryMatch.AlgebraicRates
import ZilberPink.BoundaryMatch.CuspRatios

/-!
# Arithmetic approximation of the logarithm at a simultaneous pole

Truncation of rational germs on the three inputs works to arbitrary
order relative to the finite invariant. Algebraic limits in homogeneous
coordinates avoid a restriction on the relative orders of contact.
-/

/-! ## Arithmetic Taylor polynomials evaluated in freely varying embeddings -/

namespace ZilberPink.Legendre.CM.PoleLimits
open Filter Topology Coordinates Node Node.HeckeTarget
noncomputable section

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {f g : B.X → ℂ}

theorem Scalar.constant (hf : Scalar hb f) (q : Coeff) : Scalar hb (fun _ => (q : ℂ)) := by
  simpa using hf.pair hf (MvPolynomial.C q)

theorem Scalar.add (hf : Scalar hb f) (hg : Scalar hb g) :
    Scalar hb (fun x => f x + g x) := by
  simpa using hf.shear hg 1 0

theorem Scalar.mul (hf : Scalar hb f) (hg : Scalar hb g) :
    Scalar hb (fun x => f x * g x) := by
  let P : MvPolynomial (Fin 2) Coeff := MvPolynomial.X 0 * MvPolynomial.X 1
  have he : (fun x => MvPolynomial.aeval ![f x, g x] P) = (fun x => f x * g x) := by
    funext x
    simp [P, map_mul]
  rw [←he]
  exact hf.pair hg P

theorem Scalar.pow (hf : Scalar hb f) (n : ℕ) : Scalar hb (fun x => f x^n) := by
  simpa using hf.pair hf (MvPolynomial.X 0 ^ n)

theorem Scalar.sub (hf : Scalar hb f) (hg : Scalar hb g) :
    Scalar hb (fun x => f x - g x) := by
  let P : MvPolynomial (Fin 2) Coeff := MvPolynomial.X 0 - MvPolynomial.X 1
  have he : (fun x => MvPolynomial.aeval ![f x, g x] P) = (fun x => f x - g x) := by
    funext x
    simp [P, map_sub]
  rw [←he]
  exact hf.pair hg P

variable {I : Type} (u : I → B.X) (σ : I → ℂ ≃+* ℂ)

theorem Scalar.relation_at (hf : Scalar hb f) (hg : Scalar hb g)
    (hd : sdim (whole B.X) ≤ 1) (U : Ultrafilter I) :
    Related U (fun i => σ i (f (u i))) (fun i => σ i (g (u i))) := by
  obtain ⟨P, hP, he⟩ := hf.relation hg hd
  exact Related.conjugate U σ ⟨P, hP, .of_forall fun i => he (u i)⟩

variable {u σ} {l : Filter I}

theorem Scalar.jet (hf : Scalar hb f) (ht : Tendsto (fun i => σ i (f (u i))) l (𝓝 0))
    {F : ℂ → ℂ} (hF : RationalGerm F) (k : ℕ) :
    ∃ g : B.X → ℂ, Scalar hb g ∧
      ∀ᶠ i in l, ‖F (σ i (f (u i))) - σ i (g (u i))‖ ≤ ‖σ i (f (u i))‖ ^ k := by
  have hc {F : ℂ → ℂ} (h : RationalGerm F) :
      Scalar hb (fun _ => F 0) ∧ ∀ i, σ i (F 0) = F 0 := by
    obtain ⟨q, he⟩ := h.value
    rw [←he]
    exact ⟨by simpa using hf.constant (q : Coeff), fun i => by simp⟩
  induction k generalizing F with
  | zero =>
    refine ⟨fun _ => F 0, (hc hF).1, ?_⟩
    have hd := (hF.analytic.continuousAt.tendsto.comp ht).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hd] with i hi
    rw [(hc hF).2 i, pow_zero]
    simpa only [dist_eq_norm, Function.comp_apply] using hi.le
  | succ k ih =>
    obtain ⟨g, hg, he⟩ := ih hF.tail
    refine ⟨fun x => f x * g x + F 0, (hf.mul hg).add (hc hF).1, ?_⟩
    filter_upwards [he] with i hi
    let t := σ i (f (u i))
    have hv : t * dslope F 0 t = F t - F 0 := by
      simpa using sub_smul_dslope F 0 t
    rw [map_add, map_mul, (hc hF).2 i, pow_succ']
    rw [show F t - (t * σ i (g (u i)) + F 0) = t * (dslope F 0 t - σ i (g (u i))) by rw [mul_sub, hv]; ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Taylor approximation of a cusp logarithm in varying embeddings

A scalar tending to zero on an arithmetic curve has some power
dominated by the prescribed small parameter. This allows comparison
of Taylor remainders even when the arguments have different rates.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Filter Topology Coordinates Node
noncomputable section

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {I : Type}
  {U : Ultrafilter I} {w : I → B.X} {σ : I → ℂ ≃+* ℂ} {S X Y : I → ℂ}

/-- Approximation at every order by conjugates of arithmetic regular
functions. The approximating function is independent of the index. -/
private structure Approximable (hb : B.M.StableOverAlgebraics) (U : Ultrafilter I)
    (w : I → B.X) (σ : I → ℂ ≃+* ℂ) (S X : I → ℂ) : Prop where
  limit : Tendsto X (U : Filter I) (𝓝 0)
  jet : ∀ k : ℕ, ∃ h : B.X → ℂ, Scalar hb h ∧
    ∀ᶠ i in (U : Filter I), ‖X i - σ i (h (w i))‖ ≤ ‖S i‖ ^ k

namespace Approximable

private theorem germ {s f : B.X → ℂ} (hs : Scalar hb s) (hf : Scalar hb f)
    (hd : sdim (whole B.X) ≤ 1) (sn : ∀ x, s x ≠ 0)
    (hS : Tendsto (fun i => σ i (s (w i))) (U : Filter I) (𝓝 0))
    (hX : Tendsto (fun i => σ i (f (w i))) (U : Filter I) (𝓝 0))
    {F : ℂ → ℂ} (hF : RationalGerm F) (hz : F 0 = 0) :
    Approximable hb U w σ (fun i => σ i (s (w i))) (fun i => F (σ i (f (w i)))) := by
  obtain ⟨_, d, _, he⟩ := (hf.relation_at hs hd U (u:=w) (σ:=σ)).rate hS
    (.of_forall fun i => (map_ne_zero (σ i)).mpr (sn _)) hX
  refine ⟨by simpa only [hz, Function.comp_def] using hF.analytic.continuousAt.tendsto.comp hX, fun k => ?_⟩
  obtain ⟨g, hg, hk⟩ := hf.jet hX hF (d*k)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hk, he] with i hk he
  rw [sub_zero] at he
  rw [pow_mul] at hk
  exact hk.trans (pow_le_pow_left₀ (by positivity) he k)

private theorem half {X : I → ℂ} (h : Tendsto X (U : Filter I) (𝓝 0)) :
    ∀ᶠ i in (U : Filter I), ‖X i‖ ≤ 1/2 :=
  h.norm.eventually (eventually_le_nhds (by norm_num : ‖(0:ℂ)‖ < 1/2))

private theorem half_error {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/2) (k : ℕ) :
    t^(k+1) + t^(k+1) ≤ t^k := by
  rw [pow_succ, ←mul_add]
  exact mul_le_of_le_one_right (pow_nonneg ht _) (by linarith)

private theorem add (hX : Approximable hb U w σ S X) (hY : Approximable hb U w σ S Y)
    (hS : Tendsto S (U : Filter I) (𝓝 0)) :
    Approximable hb U w σ S (fun i => X i + Y i) := by
  refine ⟨by simpa only [add_zero] using hX.limit.add hY.limit, fun k => ?_⟩
  obtain ⟨f, hf, hf'⟩ := hX.jet (k+1)
  obtain ⟨g, hg, hg'⟩ := hY.jet (k+1)
  refine ⟨_, hf.add hg, ?_⟩
  filter_upwards [hf', hg', half hS] with i h₁ h₂ h
  rw [map_add, add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans (half_error (norm_nonneg _) h k))

private theorem mul (hX : Approximable hb U w σ S X) (hY : Approximable hb U w σ S Y)
    (hS : Tendsto S (U : Filter I) (𝓝 0)) :
    Approximable hb U w σ S (fun i => X i * Y i) := by
  refine ⟨by simpa only [mul_zero] using hX.limit.mul hY.limit, fun k => ?_⟩
  obtain ⟨f, hf, hf'⟩ := hX.jet (k+1)
  obtain ⟨g, hg, hg'⟩ := hY.jet (k+1)
  refine ⟨_, hf.mul hg, ?_⟩
  filter_upwards [hf', hg', half hS, half hX.limit, half hY.limit] with i h₁ h₂ h hx hy
  let a := σ i (f (w i))
  let b := σ i (g (w i))
  have hb' : ‖b‖ ≤ 1 := by
    have hp : ‖S i‖^(k+1) ≤ ‖S i‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith))
    have he := norm_sub_norm_le b (Y i)
    rw [norm_sub_rev] at he
    change ‖Y i-b‖ ≤ _ at h₂
    linarith
  rw [map_mul]
  change ‖X i * Y i - a*b‖ ≤ _
  rw [show X i * Y i - a*b = (X i - a)*b + X i*(Y i - b) by ring]
  refine (norm_add_le ..).trans ((add_le_add ?_ ?_).trans (half_error (norm_nonneg _) h k))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans h₁
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : ‖X i‖ ≤ 1)).trans h₂

private theorem pow_succ (hX : Approximable hb U w σ S X) (hS : Tendsto S (U : Filter I) (𝓝 0)) (k : ℕ) :
    Approximable hb U w σ S (fun i => X i ^ (k+1)) := by
  induction k with
  | zero => simpa using hX
  | succ k ih => simpa only [_root_.pow_succ] using ih.mul hX hS

end Approximable

/-- For each prescribed order, a single arithmetic function approximates
 the sixth power of the cusp logarithm eventually along the ultrafilter. -/
theorem cuspTerm_jet (U : Ultrafilter I) (w : I → B.X) (σ : I → ℂ ≃+* ℂ)
    {f g s : B.X → ℂ} (hf : Scalar hb f) (hg : Scalar hb g) (hs : Scalar hb s)
    (fn : ∀ x, f x ≠ 0) (gn : ∀ x, g x ≠ 0) (sn : ∀ x, s x ≠ 0) (hd : sdim (whole B.X) ≤ 1)
    (hS : Tendsto (fun i => σ i (s (w i))) (U : Filter I) (𝓝 0))
    (hX : Tendsto (fun i => (σ i (f (w i)))⁻¹) (U : Filter I) (𝓝 0))
    (hY : Tendsto (fun i => (σ i (g (w i)))⁻¹) (U : Filter I) (𝓝 0))
    {m n : ℕ} (hR : Tendsto (fun i => σ i (g (w i))^n / σ i (f (w i))^m - 1) (U : Filter I) (𝓝 0))
    {u : ℂ → ℂ} (hu : RationalGerm u) (h₀ : u 0 = 1) (k : ℕ) :
    ∃ h : B.X → ℂ, Scalar hb h ∧ ∀ᶠ i in (U : Filter I),
      ‖TwoPoles.cuspTerm u m n (σ i (f (w i))) (σ i (g (w i))) ^ 6 - σ i (h (w i))‖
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
    (ha.add (aux hf fn hX (natCast_mem rationalField m)) hS).add
      (aux hg gn hY (rationalField.neg_mem (natCast_mem rationalField n))) hS
  have him : Tendsto (fun i => (L i).im) (U : Filter I) (𝓝 0) :=
    (Complex.continuous_im.tendsto 0).comp hL.limit
  have hn := hu.analytic.continuousAt.eventually_ne (show u 0 ≠ 0 by simp [h₀])
  obtain ⟨a, ha, he⟩ := (hL.pow_succ hS 5).jet k
  refine ⟨a, ha, ?_⟩
  filter_upwards [he, hX.eventually hn, hY.eventually hn, him.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos)),
    him.eventually (gt_mem_nhds Real.pi_pos)] with i hi hx hy h₁ h₂
  have hr : Y i^n / X i^m ≠ 0 := div_ne_zero (pow_ne_zero _ ((map_ne_zero (σ i)).mpr (gn _)))
    (pow_ne_zero _ ((map_ne_zero (σ i)).mpr (fn _)))
  have hexp : Complex.exp (L i) = Y i^n / X i^m * u (X i)⁻¹ ^ m / u (Y i)⁻¹ ^ n := by
    unfold L
    rw [neg_mul, ←sub_eq_add_neg, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_log hr, Complex.exp_log hx, Complex.exp_log hy]
  change ‖TwoPoles.cuspTerm u m n (X i) (Y i)^6 - σ i (a (w i))‖ ≤ ‖S i‖^k
  rw [TwoPoles.cuspTerm, ←hexp, Complex.log_exp h₁ h₂.le]
  exact hi

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.CM.PoleLimits
open Filter Topology Node Coordinates TwoPoles
noncomputable section

variable {I : Type} {B : ModelObj} {hb : B.M.StableOverAlgebraics}
    (U : Ultrafilter I) (w : I → B.X) (σ : I → ℂ ≃+* ℂ)
    {f g s : B.X → ℂ} (hf : Scalar hb f) (hg : Scalar hb g) (hs : Scalar hb s)
    (fn : ∀ x, f x ≠ 0) (gn : ∀ x, g x ≠ 0) (sn : ∀ x, s x ≠ 0) (hd : sdim (whole B.X) ≤ 1)
    {a : I → ℝ}
    (hS : Rapid U a (fun i => ‖σ i (s (w i))‖))
    (hX : Tendsto (fun i => (σ i (f (w i)))⁻¹) (U : Filter I) (𝓝 0))
    (hY : Tendsto (fun i => (σ i (g (w i)))⁻¹) (U : Filter I) (𝓝 0))
    {m n : ℕ} (hR : Tendsto (fun i => σ i (g (w i))^n / σ i (f (w i))^m - 1) (U : Filter I) (𝓝 0))
    {u : ℂ → ℂ} (hu : RationalGerm u) (h₀ : u 0 = 1)

include hf hg hs fn gn sn hd hS hX hY hR hu h₀

/-- A limit in homogeneous coordinates permits arbitrary contact orders. -/
theorem cuspTerm_limit (e : ℕ) :
    ∃ A D : ℂ, IsAlgebraic ℚ A ∧ IsAlgebraic ℚ D ∧ (A ≠ 0 ∨ D ≠ 0) ∧
      ∃ δ : I → ℝ, Rapid U a δ ∧ ∀ᶠ i in (U : Filter I),
        let H := cuspTerm u m n (σ i (f (w i))) (σ i (g (w i))) ^ 6
        let Z := σ i (s (w i)) ^ e
        ‖A*H - D*Z‖ ≤ δ i * max ‖H‖ ‖Z‖ := by
  obtain ⟨G, hG, h⟩ := cuspTerm_jet U w σ hf hg hs fn gn sn hd
    (tendsto_zero_iff_norm_tendsto_zero.mpr hS.limit) hX hY hR hu h₀ (e+1)
  have ht := (hG.mul ((hs.inv sn).pow e)).relation_at w σ hs hd U
  have ht' : Related U (fun i => σ i (G (w i)) / σ i (s (w i))^e) (fun i => σ i (s (w i))) := by
    simpa only [map_mul, map_pow, map_inv₀, inv_pow, div_eq_mul_inv] using ht
  have hn : ∀ᶠ i in (U : Filter I), σ i (s (w i)) ≠ 0 :=
    .of_forall fun i => (map_ne_zero (σ i)).mpr (sn _)
  refine ht'.near_projective hS hn (hn.mono fun _ h => pow_ne_zero _ h) ?_
  simpa only [norm_pow, pow_succ'] using h

end
end ZilberPink.Legendre.CM.PoleLimits
