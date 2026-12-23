import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ZilberPink.PoleCurve.Projection

/-!
# Isolating a pole on a plane curve
-/

/-!
## Interpolation with a prescribed pole

Reduce a given polynomial modulo the monic curve equation. A multiplier
in the base variable kills a prescribed band of coefficients of this
remainder. The size of the band is independent of the pole order.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

private theorem exists_multiplier (m l k n : ℕ) (hn : m * l < n)
    (r : ℕ → Polynomial K) :
    ∃ h : Polynomial K, h ≠ 0 ∧ h.natDegree < n ∧
      ∀ i < m, ∀ j < l, (h * r i).coeff (k + j) = 0 := by
  let T : (degreeLT K n) →ₗ[K] (Fin m × Fin l → K) :=
    { toFun := fun h b => (h.val * r b.1.val).coeff (k + b.2.val)
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp }
  have hd : Module.finrank K (Fin m × Fin l → K) < Module.finrank K (degreeLT K n) := by
    rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact hn
  letI := (degreeLTEquiv K n).symm.finiteDimensional
  obtain ⟨h, hh, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (T.ker_ne_bot_of_finrank_lt hd)
  have hne : h.val ≠ 0 := fun e => h₀ (Subtype.ext e)
  refine ⟨h.val, hne, (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp h.property), ?_⟩
  exact fun i hi j hj => congrFun (show T h = 0 from hh) (⟨i, hi⟩, ⟨j, hj⟩)

private def low (k : ℕ) (r : Polynomial K) :=
  ∑ j ∈ Finset.range k, monomial j (r.coeff j)

private theorem low_coeff (k : ℕ) (r : Polynomial K) (j : ℕ) :
    (low k r).coeff j = if j < k then r.coeff j else 0 := by
  simp only [low, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

/-- The polynomial F has weighted degree at most n for weights (1, d).
On the monic equation P it equals h(x) G(x, y)^n modulo x^n. -/
theorem pole_interpolation {P : Polynomial (Polynomial K)} (hm : P.Monic)
    (G : Polynomial (Polynomial K)) (d : ℕ) :
    ∃ (n : ℕ) (h : Polynomial K) (F H : Polynomial (Polynomial K)),
      0 < n ∧ h ≠ 0 ∧ h.natDegree < n ∧
      (∀ i ∈ F.support, (F.coeff i).natDegree + d * i ≤ n) ∧
      F = C h * ((G ^ n) %ₘ P) + C (X ^ n) * H := by
  classical
  let m := P.natDegree + 1
  let l := d * m
  let k := m * l + 1
  let n := k + l
  let R := G ^ n %ₘ P
  have hd : R.natDegree < m := Nat.lt_succ_of_le (natDegree_modByMonic_le _ hm)
  obtain ⟨h, hn, hh, hr⟩ := exists_multiplier m l k n (by unfold n k; omega) R.coeff
  let F := ∑ i ∈ Finset.range m, monomial i (low k (h * R.coeff i))
  have he (i) : F.coeff i = if i < m then low k (h * R.coeff i) else 0 := by
    simp only [F, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hf (i) (hi : i ∈ F.support) : (F.coeff i).natDegree + d * i ≤ n := by
    have hi' : i < m := by
      by_contra h'
      exact mem_support_iff.mp hi (by rw [he, if_neg h'])
    apply Nat.add_le_add _ (Nat.mul_le_mul_left d hi'.le)
    rw [he, if_pos hi']
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [low_coeff, if_neg (by omega)]
  have hv : C (X ^ n) ∣ F - C h * R := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [coeff_sub, coeff_C_mul, he]
    by_cases hi : i < m
    · rw [if_pos hi, X_pow_dvd_iff]
      intro j hj
      rw [coeff_sub, low_coeff, sub_eq_zero]
      by_cases hj' : j < k
      · rw [if_pos hj']
      have := hr i hi (j - k) (by unfold n at hj; omega)
      rw [Nat.add_sub_of_le (by omega : k ≤ j)] at this
      rw [if_neg hj', this]
    rw [if_neg hi, coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i), mul_zero, sub_zero]
    exact dvd_zero _
  obtain ⟨H, heq⟩ := hv
  exact ⟨n, h, F, H, Nat.zero_lt_of_lt hh, hn, hh, hf, sub_eq_iff_eq_add'.mp heq⟩

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## An auxiliary pole at a single point of a monic plane curve

Factor the fiber over zero into a power of the desired root and the
complementary factor G. Interpolate a multiple of G^n modulo the nth
power of the base parameter. This produces a quotient bounded at infinity
and at the remaining roots, with a pole along every branch of the chosen
point on which the base coordinate is nonzero.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Polynomial Node.HeckeTarget Filter Set
open scoped Topology
noncomputable section

private theorem plane_y (p : Polynomial Coeff) (u v : ℂ) :
    planeValue (p.map C) u v = baseEval v p := by
  unfold planeValue
  rw [eval₂_map, show (baseEval u).comp C = algebraMap Coeff ℂ by ext; simp [baseEval]]
  rfl

private theorem factor_at (p : Polynomial Coeff) (hp : p ≠ 0) (a : Coeff) :
    ∃ (k : ℕ) (q : Polynomial Coeff), p = (X - C a) ^ k * q ∧ baseEval a q ≠ 0 := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  refine ⟨_, q, he, ?_⟩
  change q.eval₂ (algebraMap Coeff ℂ) ((algebraMap Coeff ℂ) a) ≠ 0
  rw [eval₂_at_apply, _root_.map_ne_zero]
  exact fun h => hq (dvd_iff_isRoot.mpr h)

private theorem split_fiber {P : Polynomial (Polynomial Coeff)} (hP : P.Monic) (b : Coeff) :
    ∃ (e : ℕ) (G J : Polynomial (Polynomial Coeff)), planeValue G 0 b ≠ 0 ∧
      ∀ u v, planeValue P u v = 0 → (v - (b : ℂ)) ^ e * planeValue G u v = u * planeValue J u v := by
  let p := P.map (evalRingHom (0 : Coeff))
  obtain ⟨e, g, he, hg⟩ := factor_at p (hP.map _).ne_zero b
  have hd : C X ∣ p.map C - P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    simp [X_dvd_iff, coeff_sub, coeff_map, p, coeff_zero_eq_eval_zero]
  obtain ⟨J, hJ⟩ := hd
  refine ⟨e, g.map C, J, by rwa [plane_y], fun u v hv => ?_⟩
  have ht := congrArg (eval₂RingHom (baseEval u) v) hJ
  rw [map_sub, map_mul] at ht
  change planeValue (p.map C) u v - planeValue P u v =
    (C X).eval₂ (baseEval u) v * planeValue J u v at ht
  rw [plane_y, hv, sub_zero, eval₂_C, show baseEval u X = u by simp [baseEval],
    he, map_mul, map_pow, map_sub, show baseEval v X = v by simp [baseEval],
    show baseEval v (C b) = (b : ℂ) from eval₂_C _ _] at ht
  rwa [plane_y]

private theorem interpolation_eval {P G F H : Polynomial (Polynomial Coeff)}
    {h : Polynomial Coeff} {n : ℕ} (he : F = C h * ((G ^ n) %ₘ P) + C (X ^ n) * H)
    {u v : ℂ} (hv : planeValue P u v = 0) :
    planeValue F u v = baseEval u h * (planeValue G u v) ^ n + u ^ n * planeValue H u v := by
  unfold planeValue at hv ⊢
  rw [he, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C,
    eval₂_modByMonic_eq_self_of_root hv, eval₂_pow, map_pow,
    show baseEval u X = u by simp [baseEval]]

private theorem origin_order {h : Polynomial Coeff} {n : ℕ} (hh : h ≠ 0) (hd : h.natDegree < n) :
    ∃ (k : ℕ) (H : Polynomial Coeff), k < n ∧ baseEval 0 H ≠ 0 ∧ ∀ u, baseEval u h = u ^ k * baseEval u H := by
  obtain ⟨k, H, he, hH⟩ := factor_at h hh 0
  rw [C_0, sub_zero] at he
  have h₀ : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  rw [he, natDegree_X_pow_mul k h₀] at hd
  refine ⟨k, H, by omega, hH, fun u => ?_⟩
  rw [he, map_mul, map_pow, show baseEval u X = u by simp [baseEval]]

private theorem pole_local (b : ℂ) (D : ℂ → ℂ → Prop) (t : ℂ → ℂ → ℂ)
    {q : ℂ × ℂ → ℂ} (hc : Continuous q) (h₀ : q (0, b) ≠ 0)
    {k : ℕ} (hk : 0 < k) (he : ∀ u v, D u v → u ≠ 0 → u ^ k * t u v = q (u, v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v, D u v → u ≠ 0 → max ‖u‖ ‖v - b‖ < ε → ε ≤ ‖u‖ * ‖t u v‖ := by
  let δ := ‖q (0, b)‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr h₀)
  have hh : ∀ᶠ z in 𝓝 (0, b), δ < ‖q z‖ :=
    continuousAt_const.eventually_lt hc.norm.continuousAt (half_lt_self (norm_pos_iff.mpr h₀))
  obtain ⟨r, hr, hw⟩ := Metric.eventually_nhds_iff.mp hh
  let ε := min δ (min r 1)
  refine ⟨ε, by positivity, fun u v h huv hn => ?_⟩
  have hd : dist (u, v) (0, b) < r := by
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    exact hn.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hu : ‖u‖ ≤ 1 := (le_max_left ..).trans (hn.le.trans ((min_le_right ..).trans (min_le_right ..)))
  have hp : ‖u‖ ^ k ≤ ‖u‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg u) hu hk
  have hx := hw hd
  rw [← he u v h huv, norm_mul, norm_pow] at hx
  exact (min_le_left ..).trans (hx.le.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))

/-- A rational function whose large values occur only near (0, b).
It grows at least as rapidly as a simple pole in the base coordinate. -/
theorem exists_isolated_pole {P : Polynomial (Polynomial Coeff)} (hP : P.Monic) (b : Coeff) :
    ∃ (n : ℕ) (F : MvPolynomial (Fin 2) Coeff), 0 < n ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ u v, planeValue P u v = 0 →
        B < ‖poleValue n F u v‖ → max ‖u‖ ‖v - (b : ℂ)‖ < ε) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ u v, planeValue P u v = 0 → u ≠ 0 →
        max ‖u‖ ‖v - (b : ℂ)‖ < ε → ε ≤ ‖u‖ * ‖poleValue n F u v‖) := by
  obtain ⟨e, G, J, hG, hJ⟩ := split_fiber hP b
  obtain ⟨A, d, hA, hd⟩ := monic_plane_growth hP
  obtain ⟨n, h, F, H, hn, h₀, hh, hw, he⟩ := pole_interpolation hP G d
  obtain ⟨f, hf⟩ := plane_representation F
  let t := poleValue n f
  have ht (u v : ℂ) : t u v = planeValue F u v / u ^ n := by simp only [t, poleValue, hf]
  refine ⟨n, f, hn, ?_, ?_⟩
  · obtain ⟨B, hB, hb⟩ := weighted_plane_growth F hA hw
    intro ε hε
    let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) A
    let K' := K ∩ {z | ε ≤ ‖z.2 - (b : ℂ)‖}
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const (by fun_prop))
    let q := fun z : ℂ × ℂ => baseEval z.1 h * (planeValue J z.1 z.2 / (z.2 - (b : ℂ)) ^ e) ^ n +
      planeValue H z.1 z.2
    have hc : ContinuousOn q K' := by
      have hr : ContinuousOn (fun z : ℂ × ℂ => planeValue J z.1 z.2 / (z.2 - (b : ℂ)) ^ e) K' := by
        refine (continuous_planeValue J).continuousOn.div (by fun_prop) ?_
        exact fun z hz => pow_ne_zero _ (norm_pos_iff.mp (hε.trans_le hz.2))
      exact (((continuous_baseEval h).comp continuous_fst).continuousOn.mul (hr.pow n)).add
        (continuous_planeValue H).continuousOn
    obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hc
    refine ⟨max B (max (B / ε ^ n) C), fun u v hv hlarge => ?_⟩
    change _ < ‖t u v‖ at hlarge
    have hu : u ≠ 0 := by
      rintro rfl
      rw [ht, zero_pow hn.ne', div_zero, norm_zero] at hlarge
      exact (hB.trans (le_max_left ..)).not_gt hlarge
    have hv' := hd u v hv
    have hf' := hb u v hv'
    have hh' : ‖t u v‖ = ‖planeValue F u v‖ / ‖u‖ ^ n := by rw [ht, norm_div, norm_pow]
    have hu' : ‖u‖ ≤ 1 := by
      by_contra! hl
      rw [max_eq_left hl.le] at hf'
      rw [hh'] at hlarge
      exact hlarge.not_ge (((div_le_iff₀ (by positivity)).mpr hf').trans (le_max_left ..))
    rw [max_eq_right hu', one_pow, mul_one] at hf' hv'
    have hx : ‖u‖ < ε := by
      by_contra! hl
      have hq : ‖t u v‖ ≤ B / ε ^ n := by
        rw [hh']
        exact div_le_div₀ hB hf' (pow_pos hε _) (pow_le_pow_left₀ hε.le hl _)
      exact hlarge.not_ge (hq.trans ((le_max_left ..).trans (le_max_right ..)))
    refine max_lt hx ?_
    by_contra! hl
    have hz : (u, v) ∈ K' := ⟨⟨by simpa using hu', by simpa using hv'⟩, hl⟩
    have hy : v - (b : ℂ) ≠ 0 := norm_pos_iff.mp (hε.trans_le hl)
    have hj : planeValue G u v = u * (planeValue J u v / (v - (b : ℂ)) ^ e) := by
      rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ hy), mul_comm]
      exact hJ u v hv
    have hq : t u v = q (u, v) := by
      rw [ht, interpolation_eval he hv, hj, mul_pow, div_eq_iff (pow_ne_zero _ hu)]
      unfold q
      ring
    rw [hq] at hlarge
    exact hlarge.not_ge ((hC _ hz).trans ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨k, h', hk, hne, hval⟩ := origin_order h₀ hh
  let q := fun z : ℂ × ℂ => baseEval z.1 h' * planeValue G z.1 z.2 ^ n +
    z.1 ^ (n - k) * planeValue H z.1 z.2
  have hc : Continuous q := (((continuous_baseEval h').comp continuous_fst).mul
    ((continuous_planeValue G).pow n)).add ((continuous_fst.pow _).mul (continuous_planeValue H))
  have hpos : 0 < n - k := Nat.sub_pos_of_lt hk
  have hnz : q (0, b) ≠ 0 := by
    simp only [q, zero_pow hpos.ne', zero_mul, add_zero]
    exact mul_ne_zero hne (pow_ne_zero _ hG)
  apply pole_local (b : ℂ) (fun u v => planeValue P u v = 0) t hc hnz hpos
  intro u v hv hu
  rw [ht, interpolation_eval he hv, hval, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hu)]
  have hw' : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
  unfold q
  rw [hw']
  ring

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Limits detected by a single pole

On a monic plane equation, the first coordinate is eventually nonzero
as one approaches the origin through other points. The pole tends to
infinity there, and a large pole forces both coordinates to be small.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Filter Node.HeckeTarget
open scoped Topology
noncomputable section

variable {X : Type*} {u v : X → ℂ} {P : Polynomial (Polynomial Coeff)}

private theorem eventually_off_axis (hP : P.Monic)
    (he : ∀ x, planeValue P (u x) (v x) = 0)
    (hz : ∀ x, u x = 0 → v x ≠ 0) {l : Filter X}
    (hv : Tendsto v l (𝓝 0)) : ∀ᶠ x in l, u x ≠ 0 := by
  let S := {w : ℂ | planeValue P 0 w = 0} \ {0}
  have hs : S.Finite := (finite_monic_fiber hP 0).subset (fun _ hx => hx.1)
  have h₀ : (0:ℂ) ∈ Sᶜ := by simp [S]
  filter_upwards [hv.eventually (hs.isClosed.isOpen_compl.mem_nhds h₀)] with x hx
  intro h
  exact hx ⟨by simpa only [h] using he x, hz x h⟩

theorem pole_tendsto (hP : P.Monic) (he : ∀ x, planeValue P (u x) (v x) = 0)
    (hz : ∀ x, u x = 0 → v x ≠ 0) {l : Filter X}
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    ∃ (n : ℕ) (F : MvPolynomial (Fin 2) Coeff), 0 < n ∧
      Tendsto (fun x => ‖poleValue n F (u x) (v x)‖) l atTop ∧
      ∀ m : Filter X, Tendsto (fun x => ‖poleValue n F (u x) (v x)‖) m atTop →
        Tendsto u m (𝓝 0) ∧ Tendsto v m (𝓝 0) := by
  obtain ⟨n, F, hn, hup, ε, hε, hlo⟩ := exists_isolated_pole hP 0
  simp only [show ((0:Coeff):ℂ) = 0 from rfl, sub_zero] at hup hlo
  refine ⟨n, F, hn, tendsto_atTop.mpr ?_, fun m hm => ?_⟩
  · intro R
    have hu₀ : Tendsto (fun x => ‖u x‖) l (𝓝 0) := by simpa only [norm_zero] using hu.norm
    have hv₀ : Tendsto (fun x => ‖v x‖) l (𝓝 0) := by simpa only [norm_zero] using hv.norm
    have huR : Tendsto (fun x => ‖u x‖ * R) l (𝓝 0) := by
      simpa only [zero_mul] using hu₀.mul_const R
    filter_upwards [eventually_off_axis hP he hz hv, hu₀.eventually (gt_mem_nhds hε),
      hv₀.eventually (gt_mem_nhds hε), huR.eventually (gt_mem_nhds hε)] with x hx h₁ h₂ h₃
    exact le_of_not_gt fun h => (not_lt_of_ge (hlo _ _ (he x) hx (max_lt h₁ h₂)))
      ((mul_le_mul_of_nonneg_left h.le (norm_nonneg _)).trans_lt h₃)
  have hs (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x in m, ‖u x‖ < δ ∧ ‖v x‖ < δ := by
    obtain ⟨C, hC⟩ := hup δ hδ
    filter_upwards [hm.eventually (eventually_gt_atTop C)] with x hx
    exact max_lt_iff.mp (hC _ _ (he x) hx)
  constructor
  · exact Metric.tendsto_nhds.mpr fun δ hδ => (hs δ hδ).mono fun x hx => by
      simpa only [dist_zero_right] using hx.1
  exact Metric.tendsto_nhds.mpr fun δ hδ => (hs δ hδ).mono fun x hx => by
    simpa only [dist_zero_right] using hx.2

theorem uniform_of_limits {t f : X → ℂ} {a : ℂ} {l : Filter X} [l.NeBot]
    (ht : Tendsto (fun x => ‖t x‖) l atTop)
    (hf : ∀ (m : Filter X) [m.NeBot], Tendsto (fun x => ‖t x‖) m atTop →
      Tendsto f m (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, C < ‖t x‖ → ‖f x - a‖ < ε := by
  let m := comap (fun x => ‖t x‖) atTop
  have : m.NeBot := (inferInstance : l.NeBot).mono (map_le_iff_le_comap.mp ht)
  intro ε hε
  have he := Metric.tendsto_nhds.mp (hf m tendsto_comap) ε hε
  obtain ⟨C, hC⟩ := eventually_atTop.mp (eventually_comap.mp he)
  exact ⟨C, fun x hx => by simpa only [dist_eq_norm] using hC _ hx.le x rfl⟩

end
end ZilberPink.Legendre.CM.PoleLimits
