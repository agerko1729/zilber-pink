import ZilberPink.ReachableMotion
import ZilberPink.ReachableBall
import ZilberPink.ReachablePositive

/-!
# A gap representative reachable in a prescribed low open region
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}
namespace MaximalSystem
open Metric Set

theorem exists_reached (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (y : ℕ → Vec n) (r : ℕ → ℕ), N.SeparatedAt 0 y ∧ Subpower L r u ∧
      ∀ᶠ a in (L : Filter ℕ), y a ∈ N.reached a (P a) (3*Real.exp (-(r a:ℝ))) := by
  obtain ⟨y,hy,h⟩ := N.exists_reachable_sample hu hP hx
  let Q := fun a => N.regularTests a (P a)
  have hQ : LowHeightList L u Q := low_insert hu (low_normTest hu ((N.low_jac hu).det hu)) hP
  have hz : ∀ᶠ a in (L : Filter ℕ), y a ∈ positive (Q a) :=
    h.mono fun a h => ((N.region_iff a h.source_mem.1.2.2 _ _).mp h.target_mem).1
  have hi : ∀ᶠ a in (L : Filter ℕ), (atPoint (N.p a) (y a)).det ≠ 0 := h.mono fun _ h => h.target_mem.1.2.1
  obtain ⟨G⟩ := exists_maximalSystem hu y
  have he := hy.separated hu G
  let d : ℝ := 1 + dimension N.s
  have hd : 0 < d := by unfold d; positivity
  let T := fun a (w : Vec n) => w ∈ positive (Q a) ∧
      d*‖fderiv ℂ (normalized (N.p a) (y a)) w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤ 1/2
  have ht (w : ℕ → Vec n) (hw : NegligibleNorm L u 0 (fun a => y a - w a)) : ∀ᶠ a in (L : Filter ℕ), T a (w a) := by
    have hb := (N.negligible_derivative_normalized hu he.moderate he.gap hi hw).tendsto_zero ⟨le_rfl,hu⟩
    have hh := (tendsto_const_nhds (x := d)).mul hb.norm
    rw [norm_zero,mul_zero] at hh
    exact (positive_of_negligible hu hy hQ hz hw).and (hh.eventually (eventually_le_nhds (by norm_num)))
  obtain ⟨r,hr,hb⟩ := exists_exponential_ball hu ht (32*d) (by positivity)
  let R := fun a => Real.exp (-(r a:ℝ))
  have hj : ∀ᶠ a in (L : Filter ℕ), ∃ j : Fin (dimension N.s) ↪ Fin n,
      ball (y a ∘ j) (R a) ⊆ (fun w : Vec n => w ∘ j) '' (N.reached a (P a) (3*R a) ∩ PrimeChart.locus (N.prime a)) := by
    filter_upwards [h,hb] with a h hb
    rw [mul_assoc] at hb
    exact N.reached_projection a hu h (Real.exp_pos _) hb
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hj
  obtain ⟨w,hw,h⟩ := N.exists_separatedAt_in (j:=j) (v:=fun a => y a ∘ j) ⟨le_rfl,hu⟩ (fun i => he.moderate (j i))
    (.of_forall fun a => Real.exp_pos _) (moderate_log_radius hu hr) hj
  exact ⟨w,r,hw,hr,h.mono fun _ h => h.1⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
