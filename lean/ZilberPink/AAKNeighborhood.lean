import ZilberPink.LeviMinimum
import ZilberPink.GermAnalytic

/-!
# Uniform interior neighborhoods in one projective chart
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {n : ℕ}

theorem norm_le_of_sqLength_le {x : Vec n} {r : ℝ} (hr : 0 ≤ r) (h : sqLength x ≤ r^2) : ‖x‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  rw [Complex.sq_norm]
  exact le_trans (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)) h

theorem sqLength_le_of_bounded {x : Vec n} (h : ∀ j, ‖x j‖ ≤ 1) : sqLength x ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Complex.sq_norm]
      exact pow_le_one₀ (norm_nonneg _) (h i)
    _ = _ := by simp

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] (M : ProjectiveModel X n)
    {j : Fin n} {x : X} {l : Filter ℕ} {b y : ℕ → X}

theorem tendsto_point_of_chart (hj : M.rep x j ≠ 0) (hy : ∀ᶠ a in l, M.rep (y a) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ y) l (𝓝 (M.chart j x))) : Tendsto (M.point ∘ y) l (𝓝 (M.point x)) := by
  intro U hU
  obtain ⟨W,hW,h⟩ := ((M.eventually_point_iff x (· ∈ U)).mp hU).in_chart hj
  exact (hy.and (ht.eventually hW)).mono fun _ h' => h _ h'.1 h'.2

theorem chart_interior_eventually {K : Set M.Points} (hK : K ∈ 𝓝 (M.point x))
    (hj : ∀ u ∈ K, M.rep (M.value u) j ≠ 0) (ht : Tendsto (M.point ∘ b) l (𝓝 (M.point x)))
    {s : ℕ → ℝ} (hs : Tendsto s l (𝓝 0)) (hp : ∀ᶠ a in l, 0 ≤ s a) :
    ∀ᶠ a in l, ∀ u ∈ K, sqLength (M.chart j (M.value u) - M.chart j (b a)) < (s a)^2 →
      u ∈ interior K := by
  have hj' : M.rep x j ≠ 0 := hj _ (mem_of_mem_nhds hK)
  have hh := (M.eventually_point_iff x (· ∈ interior K)).mp (interior_mem_nhds.mpr hK)
  obtain ⟨U,hU,hU'⟩ := hh.in_chart hj'
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hU
  have hb : Tendsto (M.chart j ∘ b) l (𝓝 (M.chart j x)) := (M.continuousAt_chart hj').tendsto.comp ht
  filter_upwards [hp,hs.eventually (gt_mem_nhds (half_pos hd)),(Metric.tendsto_nhds.mp hb _ (half_pos hd))]
    with a hp hs hb u hu h
  apply hU' (M.value u) (hj u hu)
  apply hδ
  rw [Metric.mem_ball]
  have h₁ : dist (M.chart j (M.value u)) (M.chart j (b a)) ≤ s a := by
    rw [dist_eq_norm]
    exact norm_le_of_sqLength_le hp h.le
  exact (dist_triangle _ (M.chart j (b a)) _).trans_lt (by dsimp only [Function.comp_apply] at hb; linarith)

end ProjectiveModel
end ZilberPink.Coordinates
