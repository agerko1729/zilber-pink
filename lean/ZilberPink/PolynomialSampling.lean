import ZilberPink.HeightTests
import ZilberPink.PolynomialDifferential
import ZilberPink.PrecisionSampling

/-!
# Sampling polynomial tests along a graph (§8.2)

The input consists of ordinary differentiable maps on unit
cubes with exponential bounds on coordinates, velocities and
their Lipschitz constants. No coefficient field is shared
between tests. One sequence of points serves all low tests.
-/

namespace ZilberPink.Sampling

open Filter Set Precision MvPolynomial

/-- Bounds on a map of a cube into complex affine space. Coordinates
are numbered by I. The dimension of the cube is s + 1. -/
structure CubeMap (I : Type) (s : ℕ) where
  z : (Fin (s + 1) → ℝ) → I → ℂ
  v : Fin (s + 1) → (Fin (s + 1) → ℝ) → I → ℂ
  R : ℝ
  one_le : 1 ≤ R
  zcont : ContinuousOn z (cube (s + 1))
  vcont : ∀ a, ContinuousOn (v a) (cube (s + 1))
  deriv : ∀ (a : Fin (s + 1)) b, b ∈ cube s → ∀ x ∈ Icc (0 : ℝ) 1, ∀ i,
    HasDerivWithinAt (fun y => z (a.insertNth y b) i) (v a (a.insertNth x b) i) (Icc 0 1) x
  zbound : ∀ t ∈ cube (s + 1), ∀ i, ‖z t i‖ ≤ R
  vbound : ∀ a t, t ∈ cube (s + 1) → ∀ i, ‖v a t i‖ ≤ R
  zlip : ∀ (a : Fin (s + 1)) b, b ∈ cube s → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    ∀ i, ‖z (a.insertNth y b) i - z (a.insertNth x b) i‖ ≤ R * |y - x|
  vlip : ∀ (a : Fin (s + 1)) b, b ∈ cube s → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    ∀ i, ‖v a (a.insertNth y b) i - v a (a.insertNth x b) i‖ ≤ R * |y - x|

namespace CubeMap

variable {I : Type} [Fintype I] {s : ℕ} (Q : CubeMap I s)

/-- Lipschitz bound for the derivatives of all tests of size k. -/
def slopeBound (k : ℕ) : ℝ :=
  2 ^ (k ^ 2) * ((k : ℝ) + 1) ^ Fintype.card I * ((k : ℝ) + 1) ^ 2 * Q.R ^ k

theorem polyDiff_lip {k : ℕ} {f : MvPolynomial I ℂ} (hf : f ∈ tests I k)
    (a : Fin (s + 1)) {b : Fin s → ℝ} (hb : b ∈ cube s)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖polyDiff f (Q.z (a.insertNth y b)) (Q.v a (a.insertNth y b)) -
      polyDiff f (Q.z (a.insertNth x b)) (Q.v a (a.insertNth x b))‖ ≤
        Q.slopeBound k * |y - x| := by
  have hx' : a.insertNth x b ∈ cube (s + 1) := by simp [hx, hb]
  have hy' : a.insertNth y b ∈ cube (s + 1) := by simp [hy, hb]
  exact polyDiff_bound Q.one_le (abs_nonneg _) (Q.zbound _ hy') (Q.zbound _ hx')
    (Q.vbound a _ hy') (Q.vbound a _ hx') (Q.zlip a b hb x hx y hy)
    (Q.vlip a b hb x hx y hy) (degree_le_of_test hf) (coeff_le_of_test hf)

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} {C : ℕ} {p : ℕ → CubeMap I s}
  (hu : 0 ≤ g ∧ Tendsto u l atTop) (hg : ((5 * (2 + Fintype.card I) : ℕ) : ℝ) ≤ g)
  (hC : ((C + 1 : ℕ) : ℝ) ≤ g)
  (hp : ∀ᶠ n in l, (p n).R ≤ Real.exp ((u n : ℝ) ^ C))

include hu hg hC hp in
theorem moderate_slope : Moderate l u g (fun n => ((p n).slopeBound (u n) : ℂ)) := by
  have h2 : (2 : ℝ) ≤ g :=
    le_trans (by exact_mod_cast (by omega : 2 ≤ 5 * (2 + Fintype.card I))) hg
  have ht : Moderate l u g (fun n => (((2 : ℝ) ^ (u n ^ 2) : ℝ) : ℂ)) := by
    apply moderate_of_exp (k := 2) hu.2 (by simpa using h2)
    refine Eventually.of_forall fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← Nat.cast_pow]
    exact two_pow_le_exp _
  have hb : Moderate l u g (fun n => (((u n : ℝ) + 1 : ℝ) : ℂ)) := by
    apply moderate_of_exp (k := 1) hu.2 (by norm_num; linarith)
    refine Eventually.of_forall fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), pow_one]
    exact Real.add_one_le_exp _
  have hr : Moderate l u g (fun n => (((p n).R ^ u n : ℝ) : ℂ)) := by
    apply moderate_of_exp hu.2 hC
    filter_upwards [hp] with n hn
    have := (p n).one_le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      pow_succ', Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hn _
  have hm := Moderate.mul hu (Moderate.mul hu
    (Moderate.mul hu ht (Moderate.pow hu hb (Fintype.card I))) (Moderate.pow hu hb 2)) hr
  simpa only [slopeBound, Complex.ofReal_mul, Complex.ofReal_pow] using hm

include hu hg hC hp in
/-- One point on each cube works for every low sequence of
polynomials. The ambient dimension and the number of parameter
directions are fixed. -/
theorem exists_samples :
    ∃ w : ℕ → Fin (s + 1) → ℝ, (∀ n, w n ∈ cube (s + 1)) ∧
      ∀ q : ℕ → MvPolynomial I ℂ, LowHeight l u q →
      Negligible l u g (fun n => eval ((p n).z (w n)) (q n)) →
      ∀ a, Negligible l u g (fun n => polyDiff (q n) ((p n).z (w n)) ((p n).v a (w n))) := by
  classical
  letI (n : ℕ) : Fintype (tests I (u n)) := (tests_finite I (u n)).fintype
  let J := fun n => (tests I (u n)) × Fin (s + 1)
  let F := fun n (i : J n) w => eval ((p n).z w) i.1.val
  let D := fun n (i : J n) w => polyDiff i.1.val ((p n).z w) ((p n).v i.2 w)
  have hj : Moderate l u g (fun n => (Fintype.card (J n) : ℂ)) := by
    have := Moderate.mul hu (moderate_tests_card I hu.2 hg) (moderate_const hu (s + 1))
    simpa only [J, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin,
      Nat.card_coe_set_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
  have hs : ∀ n, 0 ≤ (p n).slopeBound (u n) := by
    intro n
    have := (p n).one_le
    unfold slopeBound
    positivity
  obtain ⟨w, hw, hv⟩ := exists_precision_samples (I := J) (f := F) (d := D)
    hu (fun _ i => i.2) hj (moderate_slope hu hg hC hp) hs
    (fun n i => i.1.val.continuous_eval.comp_continuousOn (p n).zcont)
    (fun n i => continuousOn_polyDiff _ (p n).zcont ((p n).vcont _))
    (fun n i b hb x hx => hasDerivWithinAt_eval i.1.val ((p n).deriv i.2 b hb x hx))
    (fun n i b hb x hx y hy => (p n).polyDiff_lip i.1.property i.2 hb hx hy)
  refine ⟨w, hw, fun q hq he a => hv _ _ ?_ he⟩
  exact hq.eventually_tests.mono fun n hn => ⟨(⟨q n, hn⟩, a), rfl, rfl⟩

end CubeMap
end ZilberPink.Sampling
