import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Nearby roots under specialization

If the leading coefficient remains nonzero, the complex polynomial
has constant degree. Avoiding a ball about the old root would bound
the modulus at its center from below by the leading modulus times
the radius to that degree. This works for multiple roots as well.
-/

namespace ZilberPink.Specialization

open Filter Polynomial
open scoped Topology

variable {R X : Type*} [CommRing R]

private theorem pow_card_le_norm_prod (s : Multiset ℂ) (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w ∈ s, ε ≤ ‖z - w‖) : ε ^ s.card ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h w (Multiset.mem_cons_self _ _))
      (ih fun v hv => h v (Multiset.mem_cons_of_mem hv)) (pow_nonneg hε _) (norm_nonneg _)

/-- A sufficiently small value forces a root inside the open ball. -/
theorem exists_root_of_small_value (p : Polynomial ℂ) (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ‖p.eval z‖ < ‖p.leadingCoeff‖ * ε ^ p.natDegree) :
    ∃ w ∈ Metric.ball z ε, p.eval w = 0 := by
  have hs := IsAlgClosed.splits p
  by_contra! h
  have hb : ∀ w ∈ p.roots, ε ≤ ‖z - w‖ := by
    intro w hw
    by_contra! hn
    have hw' : w ∈ Metric.ball z ε := by
      rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact h w hw' (isRoot_of_mem_roots hw)
  rw [hs.eval_eq_prod_roots, norm_mul, hs.natDegree_eq_card_roots] at hp
  exact hp.not_ge (mul_le_mul_of_nonneg_left (pow_card_le_norm_prod _ z hε hb) (norm_nonneg _))

/-- Coefficientwise convergence of the specializing homomorphisms
suffices, over an arbitrary filter. -/
theorem eventually_nearby_root {l : Filter X} {H : X → R →+* ℂ} {h : R →+* ℂ}
    (hH : ∀ c, Tendsto (fun t => H t c) l (𝓝 (h c))) (p : Polynomial R)
    (hp : h p.leadingCoeff ≠ 0) {z : ℂ} (hz : p.eval₂ h z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ t in l, H t p.leadingCoeff ≠ 0 ∧ ∃ w ∈ U, p.eval₂ (H t) w = 0 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have he : Tendsto (fun t => p.eval₂ (H t) z) l (𝓝 (p.eval₂ h z)) := by
    simp_rw [eval₂_eq_sum_range]
    exact tendsto_finsetSum _ fun j _ => (hH (p.coeff j)).mul_const _
  have hlt : ‖p.eval₂ h z‖ < ‖h p.leadingCoeff‖ * ε ^ p.natDegree := by
    rw [hz, norm_zero]
    exact mul_pos (norm_pos_iff.mpr hp) (pow_pos hε _)
  have hv := he.norm.eventually_lt ((hH p.leadingCoeff).norm.mul_const _) hlt
  filter_upwards [hv, (hH p.leadingCoeff).eventually_ne hp] with t ht hn
  refine ⟨hn, ?_⟩
  have hv' : ‖(p.map (H t)).eval z‖ < ‖(p.map (H t)).leadingCoeff‖ * ε ^ (p.map (H t)).natDegree := by
    rwa [← eval₂_eq_eval_map, leadingCoeff_map_of_leadingCoeff_ne_zero _ hn,
      natDegree_map_of_leadingCoeff_ne_zero _ hn]
  obtain ⟨w, hw, hew⟩ := exists_root_of_small_value _ z hε.le hv'
  exact ⟨w, hsub hw, by rwa [eval₂_eq_eval_map]⟩

theorem nearby_root [TopologicalSpace X] {H : X → R →+* ℂ} {y : X}
    (hH : ∀ c, ContinuousAt (fun t => H t c) y) (p : Polynomial R)
    (hp : H y p.leadingCoeff ≠ 0) {z : ℂ} (hz : p.eval₂ (H y) z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ t in 𝓝 y, H t p.leadingCoeff ≠ 0 ∧ ∃ w ∈ U, p.eval₂ (H t) w = 0 :=
  eventually_nearby_root hH p hp hz hU

/-- Roots of a nondegenerate specialization with algebraic
coefficients are algebraic over the rationals. -/
theorem algebraic_root {h : R →+* ℂ} (hh : ∀ c, IsAlgebraic ℚ (h c))
    (p : Polynomial R) (hp : h p.leadingCoeff ≠ 0) {z : ℂ} (hz : p.eval₂ h z = 0) :
    IsAlgebraic ℚ z := by
  let K := algebraicClosure ℚ ℂ
  let f : R →+* K := h.codRestrict K (fun c => mem_algebraicClosure_iff.mpr (hh c))
  have he : (algebraMap K ℂ).comp f = h := rfl
  have hn : p.map f ≠ 0 := by
    intro hzero
    have hc : f p.leadingCoeff = 0 := by
      rw [← coeff_natDegree, ← coeff_map, hzero, coeff_zero]
    exact hp (congrArg (fun c : K => (c : ℂ)) hc)
  have ha : IsAlgebraic K z := by
    refine ⟨p.map f, hn, ?_⟩
    rwa [aeval_def, eval₂_map, he]
  by_contra hz'
  exact (show Transcendental ℚ z from hz').algebraicClosure ha

end ZilberPink.Specialization
