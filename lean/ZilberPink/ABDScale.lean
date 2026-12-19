import ZilberPink.ZOTangent

/-!
# Choosing precision after the ordinary centers

At each center we may prescribe a neighborhood and a finite
list of polynomials over the algebraic numbers. A sufficiently
fast sequence of scales handles both requests simultaneously.
-/

namespace ZilberPink.Precision

open Coordinates Filter MvPolynomial Separation
open scoped Topology

variable {m : ℕ} {l : Filter ℕ} (hl : l ≤ atTop)

include hl in
theorem exists_fast_scale (k : ℕ → ℕ) : ∃ u, Tendsto u l atTop ∧ Subpower l k u := by
  let u := fun i => (k i + 1)^i + i
  refine ⟨u, tendsto_atTop.mpr (fun a => ((eventually_ge_atTop a).filter_mono hl).mono
    fun i hi => hi.trans (Nat.le_add_left _ _)), fun a => ?_⟩
  filter_upwards [(eventually_ge_atTop a).filter_mono hl] with i hi
  calc
    k i ^ a ≤ (k i + 1)^a := Nat.pow_le_pow_left (by omega) a
    _ ≤ (k i + 1)^i := Nat.pow_le_pow_right (by omega) hi
    _ ≤ u i := Nat.le_add_right _ _

theorem exists_finite_test_budget (E : Finset (JetRing m)) (h : ∀ p ∈ E, ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    ∃ k, ∀ p ∈ E, p ∈ tests (Fin m) k := by
  have ht (p) (hp : p ∈ E) : ∀ᶠ i in atTop, p ∈ tests (Fin m) i :=
    (lowHeight_const tendsto_id (h p hp)).eventually_tests
  exact ((eventually_all_finset E).mpr ht).exists

include hl in
theorem exists_scale_for_neighborhoods (x : ℕ → Vec m) {U : ℕ → Set (Vec m)} (hU : ∀ a, U a ∈ 𝓝 (x a))
    (E : ℕ → Finset (JetRing m)) (hE : ∀ a, ∀ p ∈ E a, ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    ∃ u, Tendsto u l atTop ∧ LowHeightList l u E ∧
      ∀ (g : ℝ), 0 ≤ g → ∀ (z : ℕ → Vec m), (∀ i, Negligible l u g (fun a => x a i - z a i)) →
        ∀ᶠ a in l, z a ∈ U a := by
  choose δ hd hball using fun a => Metric.mem_nhds_iff.mp (hU a)
  choose b hb using fun a => exists_nat_ge (1 / δ a)
  choose k hk using fun a => exists_finite_test_budget (E a) (hE a)
  let h := fun a => max (b a) (k a)
  obtain ⟨u, hu, hh⟩ := exists_fast_scale hl h
  refine ⟨u, hu, lowHeightList_of_tests hu hh (.of_forall fun a p hp =>
    tests_mono _ (le_max_right _ _) (hk a p hp)), fun g hg z hz => ?_⟩
  have hm := moderate_of_subpower (g := g) ⟨hg,hu⟩ hh
  have ht (i) : ∀ᶠ a in l, dist (z a i) (x a i) < δ a := by
    have he := ((hz i).mul_moderate ⟨hg,hu⟩ hm).tendsto_zero ⟨hg,hu⟩
    filter_upwards [he.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with a ha
    rw [dist_zero_right,norm_mul,Complex.norm_natCast] at ha
    rw [dist_comm,dist_eq_norm]
    have hle : 1 / δ a ≤ (h a : ℝ) := (hb a).trans (Nat.cast_le.mpr (le_max_left _ _))
    have hlt := (mul_le_mul_of_nonneg_left hle (norm_nonneg (x a i - z a i))).trans_lt ha
    rw [mul_one_div] at hlt
    exact (div_lt_one (hd a)).mp hlt
  filter_upwards [eventually_all.mpr ht] with a ha
  exact hball a ((dist_pi_lt_iff (hd a)).mpr ha)

end ZilberPink.Precision
