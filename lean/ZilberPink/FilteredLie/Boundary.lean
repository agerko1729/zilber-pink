import ZilberPink.FilteredLie.Saturation
import ZilberPink.FilteredLie.LogFrames

/-!
# Regular singularity along meromorphic arcs
-/

/-!
## Contact of meromorphic germs

Polynomial operations, inversion at a nonzero germ and the Euler
derivative preserve arbitrarily high contact. The required input
order may depend on the central germ and the desired output order.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Fuchsian
open scoped Topology
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)
variable {d : ℕ}

structure OrderStable (g : (ℂ → Vec d)) (a : (ℂ → Vec d) → ℂ → ℂ) : Prop where
  mero : MeromorphicAt (a g) 0
  estimate : ∀ m : ℤ, ∀ᶠ n : ℕ in atTop, ∀ f : (ℂ → Vec d),
    (∀ i, OrderAtLeast (fun t => g t i - f t i) n) → OrderAtLeast (fun t => a g t - a f t) m

namespace OrderStable
variable {g : (ℂ → Vec d)} {a b : (ℂ → Vec d) → ℂ → ℂ}

theorem const (c : ℂ) : OrderStable g (fun _ _ => c) :=
  ⟨MeromorphicAt.const _ _, fun _ => .of_forall fun _ _ _ => ⟨fun _ => 0, analyticAt_const, by simp⟩⟩

theorem var {i : Fin d} (h : MeromorphicAt (fun t => g t i) 0) :
    OrderStable g (fun f t => f t i) := by
  refine ⟨h, fun m => ?_⟩
  filter_upwards [eventually_ge_atTop m.toNat] with n hn
  exact fun f hf => (hf i).mono (by omega)

theorem add (ha : OrderStable g a) (hb : OrderStable g b) :
    OrderStable g (fun f t => a f t + b f t) := by
  refine ⟨ha.mero.add hb.mero, fun m => ?_⟩
  filter_upwards [ha.estimate m, hb.estimate m] with n hn hk
  intro f hf
  exact ((hn f hf).add (hk f hf)).congr (.of_forall fun t => by dsimp; ring)

theorem neg (ha : OrderStable g a) : OrderStable g (fun f t => -a f t) := by
  refine ⟨ha.mero.neg, fun m => ?_⟩
  filter_upwards [ha.estimate m] with n hn
  intro f hf
  exact (hn f hf).neg.congr (.of_forall fun t => by dsimp; ring)

theorem mul (ha : OrderStable g a) (hb : OrderStable g b) :
    OrderStable g (fun f t => a f t * b f t) := by
  obtain ⟨p, hp⟩ := OrderAtLeast.of_mero ha.mero
  obtain ⟨q, hq⟩ := OrderAtLeast.of_mero hb.mero
  refine ⟨ha.mero.mul hb.mero, fun m => ?_⟩
  filter_upwards [ha.estimate (m+q), hb.estimate (m+p), hb.estimate (-(q:ℤ))] with n hn hk hl
  intro f hf
  have hh : OrderAtLeast (b f) (-(q:ℤ)) :=
    (hq.add (hl f hf).neg).congr (.of_forall fun t => by dsimp; ring)
  have h₁ := (hp.smul (hk f hf)).mono (m := m) (by omega)
  have h₂ := ((hn f hf).smul hh).mono (m := m) (by omega)
  exact (h₁.add h₂).congr (.of_forall fun t => by dsimp; ring)

theorem euler (ha : OrderStable g a) : OrderStable g (fun f t => t * deriv (a f) t) := by
  refine ⟨(MeromorphicAt.id 0).mul ha.mero.deriv, fun m => ?_⟩
  filter_upwards [ha.estimate m] with n hn
  intro f hf
  have hd := hn f hf
  have h : MeromorphicAt (a f) 0 :=
    (ha.mero.sub hd.mero).congr (.of_forall fun t => by dsimp; ring)
  apply hd.euler.congr
  filter_upwards [ha.mero.eventually_analyticAt, h.eventually_analyticAt] with t ht hu
  rw [deriv_fun_sub ht.differentiableAt hu.differentiableAt, smul_eq_mul, mul_sub]

theorem sum {I : Type*} (s : Finset I) (a : I → (ℂ → Vec d) → ℂ → ℂ) (h : ∀ i ∈ s, OrderStable g (a i)) :
    OrderStable g (fun f t => ∑ i ∈ s, a i f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem eval {K : Type*} [CommSemiring K] (κ : K →+* ℂ) (p : MvPolynomial (Fin d) K)
    (h : ∀ i, MeromorphicAt (fun t => g t i) 0) :
    OrderStable g (fun f t => MvPolynomial.eval₂Hom κ (f t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval₂Hom_C] using const (g := g) (κ c)
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa only [map_mul, MvPolynomial.eval₂Hom_X'] using ha.mul (var (h i))

/-- A perturbation of higher order than the denominator has the
same inverse pole bound and cannot introduce new zeros nearby. -/
private theorem inverse_bound {u v : ℂ → ℂ} {p : ℕ} (hn : ∀ᶠ t in l, u t ≠ 0)
    (h : OrderAtLeast (fun t => (u t)⁻¹) (-(p:ℤ)))
    (hd : OrderAtLeast (fun t => u t - v t) ((p:ℤ)+1)) :
    (∀ᶠ t in l, v t ≠ 0) ∧ OrderAtLeast (fun t => (v t)⁻¹) (-(p:ℤ)) := by
  obtain ⟨F, hF, he⟩ := (hd.smul h).mono (m := 1) (by omega)
  let A := fun t => 1 - t * F t
  have ha : AnalyticAt ℂ A 0 := analyticAt_const.sub (analyticAt_id.mul hF)
  have hz : A 0 ≠ 0 := by simp [A]
  have hu : ∀ᶠ t in l, v t = A t * u t := by
    filter_upwards [hn, he] with t ht h'
    simp only [zpow_one, smul_eq_mul] at h'
    unfold A
    rw [←h', sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ ht, mul_one, sub_sub_cancel]
  refine ⟨?_, ?_⟩
  · filter_upwards [hn, hu, (ha.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds] with t ht hv ha
    rw [hv]
    exact mul_ne_zero ha ht
  apply ((h.smul (OrderAtLeast.of_analytic (ha.inv hz))).mono (m := -(p:ℤ)) (by omega)).congr
  filter_upwards [hu] with t ht
  simp only [ht, smul_eq_mul, Pi.inv_apply, mul_inv_rev]

theorem inv (ha : OrderStable g a) (hn : ∀ᶠ t in l, a g t ≠ 0) :
    OrderStable g (fun f t => (a f t)⁻¹) := by
  obtain ⟨p, hp⟩ := OrderAtLeast.of_mero ha.mero.inv
  refine ⟨ha.mero.inv, fun m => ?_⟩
  filter_upwards [ha.estimate (p+1), ha.estimate (m+2*p)] with n h₁ h₂
  intro f hf
  obtain ⟨hn', hp'⟩ := inverse_bound hn hp (h₁ f hf)
  apply ((((h₂ f hf).neg.smul hp).smul hp').mono (m := m) (by omega)).congr
  filter_upwards [hn, hn'] with t ht hu
  change -(a g t - a f t) * (a g t)⁻¹ * (a f t)⁻¹ = (a g t)⁻¹ - (a f t)⁻¹
  field_simp
  ring

end OrderStable
end
end ZilberPink.Coordinates.Descent

/-!
## High order contact for a pulled-back connection

Near a meromorphic curve with nonzero denominator, perturbing the
curve to sufficiently high order changes its Euler equation by a
germ of arbitrarily high order.
-/

namespace ZilberPink.Coordinates.Descent.Chart
open Filter Matrix Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)
variable {d r : ℕ} (B : Chart d r) {g : ℂ → Vec d}
    (hg : ∀ i, MeromorphicAt (fun z => g z i) 0) (hb : ∀ᶠ z in l, g z ∈ B.domain)
include hg hb

private theorem stable_entry (i j : Fin r) :
    OrderStable g (fun f t => t * B.pullEquation f t i j) := by
  have hp (p : Poly d) := OrderStable.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) p hg
  have hd := (hp B.den).inv (hb.mono fun t ht => ht.1)
  have hk (k : Fin d) : OrderStable g (fun f t => B.K (f t) k i j) := by
    simp only [Chart.K, Fractions.eval, div_eq_mul_inv]
    exact (hp _).mul hd
  simp only [pullEquation, neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_neg, Finset.mul_sum, ← mul_assoc]
  exact (OrderStable.sum _ _ (fun k _ => (OrderStable.var (hg k)).euler.mul (hk k))).neg

theorem pullEquation_meromorphic : MeromorphicAt (B.pullEquation g) 0 := by
  have hm (i j : Fin r) : MeromorphicAt (fun t => B.pullEquation g t i j) 0 := by
    apply ((MeromorphicAt.id 0).inv.mul (B.stable_entry hg hb i j).mero).congr
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact inv_mul_cancel_left₀ ht _
  have hn (i j : Fin r) : ∀ᶠ n : ℕ in atTop,
      OrderAtLeast (fun t => B.pullEquation g t i j) (-(n:ℤ)) := by
    obtain ⟨m, h⟩ := OrderAtLeast.of_mero (hm i j)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact h.mono (by omega)
  obtain ⟨n, h⟩ := (eventually_all.mpr fun i => eventually_all.mpr (hn i)).exists
  exact (OrderAtLeast.entries h).mero

theorem pullEquation_contact (M : ℤ) :
    ∃ N : ℕ, ∀ f : ℂ → Vec d, (∀ i, OrderAtLeast (fun t => g t i - f t i) N) →
      OrderAtLeast (fun t => t • (B.pullEquation g t - B.pullEquation f t)) M := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j => (B.stable_entry hg hb i j).estimate M
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨n, fun f hf => OrderAtLeast.entries fun i j => ?_⟩
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_sub] using hn i j f hf

end
end ZilberPink.Coordinates.Descent.Chart

/-!
## Detecting filtered automorphisms on a perturbed arc

The exponent pattern from FlagJets tests the whole flag germ through
finitely many derivatives. A perturbation vanishing to higher order
at one preserves this test.
-/

namespace ZilberPink.Coordinates.Descent

open Matrix Filter AffinePrincipal FlagJets
open private jet_comp from ZilberPink.Recenter.Paths
open private steps preservation from ZilberPink.FlagJets.Preservation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

/-- The determining arc in coordinates centered at the test point. -/
def perturbed (n : ℕ) (h : ℂ → Vec d) (t : ℂ) : Vec d :=
  Recenter.path n 1 0 t + (t - 1) ^ (FlagJets.length d n + 1) • h t

@[simp] theorem perturbed_one (n : ℕ) (h : ℂ → Vec d) : perturbed n h 1 = 0 := by
  simp [perturbed]

private theorem perturbed_analytic {h : ℂ → Vec d} (hh : AnalyticAt ℂ h 1) (n : ℕ) :
    AnalyticAt ℂ (perturbed n h) 1 :=
  (Recenter.path_analytic n 1 0 1).add (((analyticAt_id.sub analyticAt_const).pow _).smul hh)

private theorem perturbed_jet {h : ℂ → Vec d} (hh : AnalyticAt ℂ h 1) {F : Vec d → ℂ}
    (hf : AnalyticAt ℂ F 0) {n k : ℕ} (hk : k ≤ FlagJets.length d n) :
    iteratedDeriv k (fun t => F (perturbed n h t)) 1 =
      iteratedDeriv k (fun t => F (arc d n t)) 0 := by
  let c := fun t : ℂ => (t - 1) ^ (FlagJets.length d n + 1) • h t
  have hc : AnalyticAt ℂ c 1 := ((analyticAt_id.sub analyticAt_const).pow _).smul hh
  have ho := (natCast_le_analyticOrderAt hc (n := FlagJets.length d n + 1)).mpr
    ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  have hj (j : ℕ) (hj : j ≤ k) : iteratedDeriv j (perturbed n h) 1 =
      iteratedDeriv j (Recenter.path n 1 (0 : Vec d)) 1 := by
    have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc).mp ho j (by omega)
    change iteratedDeriv j (fun t => Recenter.path n 1 0 t + c t) 1 = _
    rw [iteratedDeriv_fun_add (Recenter.path_analytic n 1 0 1).contDiffAt hc.contDiffAt, hz, add_zero]
  have he := jet_comp (perturbed_analytic hh n) (Recenter.path_analytic n 1 0 1)
    (F := F) (by rwa [perturbed_one]) hj
  exact he.trans (by simpa using Recenter.path_derivative n 1 hf hk)

private theorem perturbed_preserves {V : Variation (model p) r} {x : part p}
    {n : ℕ} (hn : Determines V.label p.totalDegree n) {h : ℂ → Vec d} (hh : AnalyticAt ℂ h 1)
    {A : Mat r} (ha : A.det ≠ 0)
    (hs : ∀ᶠ t in 𝓝 1, A ∈ parabolic V.label (V.H x (shift x (perturbed n h t)))) :
    (model p).Near x (fun y => A ∈ parabolicSpace V.label (V.H x y)) := by
  let C := V.H x x
  have hc : C.det ≠ 0 := (V.polarized x x (V.covers x)).basis
  have hp' : A ∈ parabolicSpace V.label C := by
    have he := hs.self_of_nhds
    rw [perturbed_one, shift_zero] at he
    exact he
  obtain ⟨F, hf⟩ := exists_normalized V x hc (fun _ => rfl)
  have hd : (A * C).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero ha hc
  obtain ⟨G, hg⟩ := exists_normalized V x hd (fun q => (columnSpace_mul ..).trans ((steps ha).mp hp' q))
  apply (hn.preserves_iff_jet ha hf hg).mpr
  have ht : Tendsto (perturbed n h) (𝓝 1) (𝓝 0) := by
    simpa only [perturbed_one] using (perturbed_analytic hh n).continuousAt.tendsto
  intro i j k hk
  have he : (fun t => F (perturbed n h t) i j) =ᶠ[𝓝 1] (fun t => G (perturbed n h t) i j) := by
    filter_upwards [hs, ht.eventually (preservation ha hf hg)] with t hs' ht'
    exact congrArg (fun B : Mat r => B i j) (ht'.mp hs')
  exact (perturbed_jet hh (hf.analytic i j) hk).symm.trans
    ((he.iteratedDeriv_eq k).trans (perturbed_jet hh (hg.analytic i j) hk))

variable {V : Variation (obj p hp).M r} {w : (obj p hp).X}
  (D : V.MonodromySplit (obj p hp).smooth w)

theorem rigid_perturbed (hi : D.flatIdeal = ⊥) (x : part p) {n : ℕ}
    (hn : Determines D.moving.variation.label p.totalDegree n) {h : ℂ → Vec d}
    (hh : AnalyticAt ℂ h 1) :
    CurveRigidAt D.moving.variation (D.E.adjointMap ℂ) (fun t => shift x (perturbed n h t)) 1 := by
  intro A ha hb hs
  simp only [perturbed_one, shift_zero] at hs
  refine Recenter.moving_flag_identity D x hi ha ?_ ((near_affine x _).mp (perturbed_preserves hn hh ha hs))
  intro u v
  rw [← D.E.adjoint_mulVec, ← D.E.adjoint_mulVec, mulVec_mulVec, mulVec_mulVec, hb u]

end
end ZilberPink.Coordinates.Descent

/-!
## Rigid Laurent approximations of meromorphic arcs

One can prescribe a meromorphic expansion at zero and test rigidity
at a chosen center above one. The punctures include zero and all
parameters where the base or the auxiliary chart equation vanishes.
-/

namespace ZilberPink.Coordinates.Descent

open Filter AffinePrincipal FlagJets
open scoped Topology
noncomputable section

private theorem laurent_approx {g : ℂ → ℂ} (hg : MeromorphicAt g 0) (N : ℕ) :
    ∃ (u : Polynomial ℂ) (s : ℕ) (a : ℂ → ℂ), AnalyticAt ℂ a 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t - u.eval t / t ^ s = t ^ N * a t := by
  obtain ⟨s, hs⟩ := hg
  let b := fun t : ℂ => t ^ s * g t
  have hb : AnalyticAt ℂ b 0 := by simpa only [sub_zero, smul_eq_mul] using hs
  obtain ⟨a, ha, he⟩ := hb.exists_eq_sum_add_pow_mul (N + s)
  let u := ∑ k ∈ Finset.range (N + s), Polynomial.X ^ k *
    Polynomial.C (iteratedDeriv k b 0 / k.factorial)
  refine ⟨u, s, a, ha, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hu : u.eval t = ∑ k ∈ Finset.range (N + s), (t ^ k / k.factorial) • iteratedDeriv k b 0 := by
    simp only [u, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h := he t
  rw [← hu, smul_eq_mul, pow_add] at h
  apply mul_right_cancel₀ (pow_ne_zero s ht)
  rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero s ht)]
  change t ^ s * g t = _ at h
  linear_combination h

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

private theorem rational_eval {g : ℂ → Vec d}
    (hg : ∀ i, ∃ u v : Polynomial ℂ, ∀ t ≠ 0, v.eval t ≠ 0 ∧ g t i = u.eval t / v.eval t)
    (q : PrimeChart.Pol d) :
    ∃ u v : Polynomial ℂ, ∀ t ≠ 0, v.eval t ≠ 0 ∧ MvPolynomial.eval (g t) q = u.eval t / v.eval t := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, 1, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, e, hce⟩ := hq
    refine ⟨a*e + b*c, b*e, fun t ht => ?_⟩
    obtain ⟨hb, h⟩ := hab t ht
    obtain ⟨he, h'⟩ := hce t ht
    simp only [map_add, h, h', Polynomial.eval_add, Polynomial.eval_mul]
    exact ⟨mul_ne_zero hb he, by field_simp⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, e, hce⟩ := hg i
    refine ⟨a*c, b*e, fun t ht => ?_⟩
    obtain ⟨hb, h⟩ := hab t ht
    obtain ⟨he, h'⟩ := hce t ht
    simp only [map_mul, MvPolynomial.eval_X, h, h', Polynomial.eval_mul]
    exact ⟨mul_ne_zero hb he, div_mul_div_comm ..⟩

private theorem analytic_poly (p : Polynomial ℂ) (x : ℂ) :
    AnalyticAt ℂ (fun t => p.eval t) x := by
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, id_eq] using
    (analyticAt_id (𝕜 := ℂ) (z := x)).aeval_polynomial p

private theorem approximate_perturbed (x : Vec d) (n : ℕ) (g : ℂ → Vec d)
    (hg : ∀ i, MeromorphicAt (fun t => g t i) 0) (N : ℕ) :
    ∃ h : ℂ → Vec d, AnalyticAt ℂ h 1 ∧
      (∀ i, ∃ u v : Polynomial ℂ, ∀ t ≠ 0, v.eval t ≠ 0 ∧
        (x + perturbed n h t) i = u.eval t / v.eval t) ∧
      ∀ i, ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t i - (x + perturbed n h t) i = t ^ N * a t := by
  let m := FlagJets.length d n + 1
  let B (i : Fin d) := Polynomial.C (x i) + Recenter.poly n 1 0 i
  let w (i : Fin d) (t : ℂ) := (g t i - (B i).eval t) / (t - 1) ^ m
  have hw (i) : MeromorphicAt (w i) 0 :=
    ((hg i).sub (analytic_poly (B i) 0).meromorphicAt).div
      ((analyticAt_id.sub analyticAt_const).pow m).meromorphicAt
  choose u s a ha he using fun i => laurent_approx (hw i) N
  let h := fun (t : ℂ) i => (u i).eval t / t ^ s i
  have hh (t : ℂ) (i : Fin d) :
      (x + perturbed n h t) i = (B i).eval t + (t - 1) ^ m * h t i := by
    simp only [perturbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, B, Polynomial.eval_add,
      Polynomial.eval_C, Recenter.eval_poly, m, add_assoc]
  refine ⟨h, analyticAt_pi_iff.mpr (fun i =>
    (analytic_poly (u i) 1).div (analyticAt_id.pow _) (by simp)), ?_, ?_⟩
  · intro i
    refine ⟨B i * Polynomial.X ^ s i + (Polynomial.X - 1) ^ m * u i, Polynomial.X ^ s i, fun t ht => ?_⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, hh, h]
    exact ⟨pow_ne_zero _ ht, by field_simp⟩
  intro i
  refine ⟨fun t => (t - 1) ^ m * a i t, ((analyticAt_id.sub analyticAt_const).pow m).mul (ha i), ?_⟩
  filter_upwards [he i, (eventually_ne_nhds (zero_ne_one : (0:ℂ) ≠ 1)).filter_mono nhdsWithin_le_nhds] with t he ht
  rw [hh]
  change (g t i - (B i).eval t) / (t - 1) ^ m - h t i = _ at he
  rw [sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr ht))] at he
  linear_combination he

variable {V : Variation (obj p hp).M r} {w : (obj p hp).X}
  (D : V.MonodromySplit (obj p hp).smooth w)

/-- A meromorphic tuple admits arbitrarily high contact with a rigid
rational curve. The prescribed ordinary point at one can be chosen
off the zeros of an auxiliary polynomial. -/
theorem exists_rigid_approximation (hi : D.flatIdeal = ⊥)
    (x : part p) (q : PrimeChart.Pol d) (hq : MvPolynomial.eval (coord x) q ≠ 0)
    (g : ℂ → Vec d) (hg : ∀ i, MeromorphicAt (fun t => g t i) 0) (N : ℕ) :
    ∃ (P : Finset ℂ) (f : ℂ → part p), 0 ∈ P ∧ 1 ∉ P ∧ f 1 = x ∧
      (∀ t ∉ P, MvPolynomial.eval (coord (f t)) q ≠ 0) ∧
      (∀ i, ∃ u v : Polynomial ℂ, ∀ t ∉ P, v.eval t ≠ 0 ∧
        coord (f t) i = u.eval t / v.eval t) ∧
      (∀ i, ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t i - coord (f t) i = t ^ N * a t) ∧
      CurveRigidAt D.moving.variation (D.E.adjointMap ℂ) f 1 := by
  classical
  obtain ⟨n, _, hn⟩ := FlagJets.exists_order D.moving.variation.label p.totalDegree
  obtain ⟨h, hh, hr, hc⟩ := approximate_perturbed (coord x) n g hg N
  let F := fun t => coord x + perturbed n h t
  let f := fun t => shift x (perturbed n h t)
  have he : F 1 = coord x := by simp [F]
  obtain ⟨u, v, hu⟩ := rational_eval (g := F) hr (p * q)
  have hu₁ : u.eval 1 ≠ 0 := by
    have hx := (hu 1 one_ne_zero).2
    rw [he, map_mul] at hx
    exact fun h₁ => mul_ne_zero (back p x).property hq (by simpa [h₁] using hx)
  have hu' : u ≠ 0 := fun he => hu₁ (by simp [he])
  let P := insert 0 u.roots.toFinset
  have hP (t : ℂ) : t ∉ P ↔ t ≠ 0 ∧ u.eval t ≠ 0 := by
    simp only [P, Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hu',
      Polynomial.IsRoot]
  have hf (t : ℂ) (ht : t ∉ P) : coord (f t) = F t ∧ MvPolynomial.eval (F t) q ≠ 0 := by
    obtain ⟨ht₀, hut⟩ := (hP t).mp ht
    obtain ⟨hv, he⟩ := hu t ht₀
    have hz : MvPolynomial.eval (F t) (p * q) ≠ 0 := he.symm ▸ div_ne_zero hut hv
    rw [map_mul, mul_ne_zero_iff] at hz
    refine ⟨?_, hz.2⟩
    have hp' : MvPolynomial.eval ((back p x).val + perturbed n h t) p ≠ 0 := hz.1
    simp only [coord, f, shift, dif_pos hp', back_into, F]
  refine ⟨P, f, Finset.mem_insert_self .., (hP 1).mpr ⟨one_ne_zero, hu₁⟩, by simp [f],
    fun t ht => (hf t ht).1.symm ▸ (hf t ht).2, ?_, ?_, rigid_perturbed D hi x hn hh⟩
  · intro i
    obtain ⟨a, b, hab⟩ := hr i
    refine ⟨a, b, fun t ht => ?_⟩
    rw [(hf t ht).1]
    exact hab t ((hP t).mp ht).1
  intro i
  obtain ⟨a, ha, he⟩ := hc i
  refine ⟨a, ha, ?_⟩
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∉ P := nhdsNE_le_cofinite _ P.finite_toSet.compl_mem_cofinite
  filter_upwards [he, ht] with t he ht
  rw [(hf t ht).1]
  exact he

end
end ZilberPink.Coordinates.Descent

/-!
## Logarithmic frames along meromorphic arcs

Each principal chart either contains or misses the punctured germ.
On any chart containing it, bound the pole order of the Euler equation
first. Approximate the arc by a rigid rational one to a precision
depending only on this bound, the chart, and the original arc. The
approximating equation inherits the pole bound, so stability transfers
its logarithmic frame to the original equation.
-/

namespace ZilberPink.Coordinates.Descent

open Filter AffinePrincipal PlaneVariation Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0 : ℂ)

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {J : Operation r} {g : ℂ → Vec d}

/-- One member of the finite principal cover contains the punctured
germ, even if the arc has poles or tends to a deleted point. -/
theorem ZariskiPresentation.exists_germ_chart (T : ZariskiPresentation (hp := hp) V J)
    (hg : ∀ i, MeromorphicAt (fun t => g t i) 0)
    (hb : ∀ᶠ t in l, MvPolynomial.eval (g t) p ≠ 0) :
    ∃ i : T.I, ∀ᶠ t in l, g t ∈ (T.B i).domain := by
  by_contra h
  have he (i : T.I) : ∀ᶠ t in l, g t ∉ (T.B i).domain := by
    obtain ⟨q, hq⟩ := (T.B i).domain_principal
    have hm : MeromorphicAt (fun t => ev (g t) q) 0 :=
      (OrderStable.eval (algebraMap _ ℂ) q hg).mero
    rcases hm.eventually_eq_zero_or_eventually_ne_zero with hz | hn
    · exact hz.mono fun t ht hd => (hq _).mp hd ht
    exact (h ⟨i, hn.mono fun t ht => (hq _).mpr ht⟩).elim
  obtain ⟨t, ht, he⟩ := (hb.and (eventually_all.mpr he)).exists
  obtain ⟨i, hi⟩ := T.cover (into p ⟨g t, ht⟩)
  exact he i (by simpa only [coord, back_into] using hi)

variable {w : (obj p hp).X} (D : V.MonodromySplit (obj p hp).smooth w)

/-- The visible adjoint presentation has a logarithmic frame at the
origin in every chart containing the arc on a punctured neighborhood. -/
theorem ZariskiPresentation.log_boundary
    (T : ZariskiPresentation (hp := hp) D.moving.variation (D.E.adjointMap ℂ))
    (hi : D.flatIdeal = ⊥)
    (hg : ∀ i, MeromorphicAt (fun t => g t i) 0)
    (hb : ∀ᶠ t in l, MvPolynomial.eval (g t) p ≠ 0) :
    (∃ i : T.I, ∀ᶠ t in l, g t ∈ (T.B i).domain) ∧
      ∀ i : T.I, (∀ᶠ t in l, g t ∈ (T.B i).domain) →
        LogFrameAt ((T.B i).pullEquation g) 0 := by
  refine ⟨T.exists_germ_chart hg hb, fun i hd => ?_⟩
  let C := T.B i
  let B := C.pullEquation g
  have hB : MeromorphicAt B 0 := C.pullEquation_meromorphic hg hd
  obtain ⟨m, hm⟩ := OrderAtLeast.of_mero ((MeromorphicAt.id 0).smul hB)
  obtain ⟨N, hN⟩ := C.pullEquation_contact hg hd ((D.s * m : ℕ) : ℤ)
  obtain ⟨q, hq⟩ := C.domain_principal
  let Q := MvPolynomial.map (algebraMap _ ℂ) q
  have hQ (z) : z ∈ C.domain ↔ MvPolynomial.eval z Q ≠ 0 := by
    rw [show MvPolynomial.eval z Q = ev z q from MvPolynomial.eval_map _ _ _, hq]
  obtain ⟨t, ht, hc⟩ := (hb.and hd).exists
  let x := into p ⟨g t, ht⟩
  have hx : MvPolynomial.eval (coord x) Q ≠ 0 := by
    simpa only [x, coord, back_into] using (hQ _).mp hc
  obtain ⟨P, f, h₀, h₁, _, hc, hr, he, hrig⟩ := exists_rigid_approximation D hi x Q hx g hg N
  let a := fun t => coord (f t)
  let A := C.pullEquation a
  have hc' (t) (ht : t ∉ P) : a t ∈ C.domain := (hQ _).mpr (hc t ht)
  have hlog : LogFrameAt A 0 :=
    (T.logarithmic_pull D.flat_bracket i (g := a) (fun t ht => ⟨rfl, hc' t ht⟩) hr h₁ hrig).finite 0 h₀
  have ha (j) : OrderAtLeast (fun t => g t j - a t j) (N : ℤ) := by
    obtain ⟨b, hb, he⟩ := he j
    exact ⟨b, hb, by simpa only [zpow_natCast, smul_eq_mul] using he⟩
  have hA : MeromorphicAt A 0 := by
    have ht : ∀ᶠ t in l, t ∉ P := nhdsNE_le_cofinite _ P.finite_toSet.compl_mem_cofinite
    refine C.pullEquation_meromorphic ?_ (ht.mono hc')
    intro j
    exact ((hg j).sub (ha j).mero).congr (.of_forall fun _ => sub_sub_cancel ..)
  have he' : OrderAtLeast (fun t => t • (B t - A t)) ((D.s * m : ℕ) : ℤ) := hN a ha
  have hm' : OrderAtLeast (fun t => t • A t) (-(m : ℤ)) := by
    apply (hm.add (he'.mono (by omega)).neg).congr
    exact .of_forall fun t => by simp [smul_sub]
  exact Saturation.perturbation hA hm' he' hlog

end
end ZilberPink.Coordinates.Descent
