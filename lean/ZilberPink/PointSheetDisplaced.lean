import ZilberPink.PointSheetUniform
import ZilberPink.PointSheetCost
import ZilberPink.PointSheetAccuracy

/-!
# Recovering arithmetic points near displaced samples

An interior limit in a standard chart excludes the missing
boundary of the model. The order of the desired approximation
can be chosen after the separated sheets are fixed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {M} [IrreducibleSpace X] {b y : ℕ → X} {x : X} {c : ℕ} {g : ℝ}

theorem exists_arithmetic_displacement (hu : Tendsto u (L : Filter ℕ) atTop)
    (hc : (c:ℝ) ≤ g) (hj : M.rep x j ≠ 0)
    (hb : ∀ᶠ a in (L : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a ^ c) (b a))
    (ht : Tendsto (M.point ∘ b) (L : Filter ℕ) (𝓝 (M.point x)))
    (hy : Tendsto (M.point ∘ y) (L : Filter ℕ) (𝓝 (M.point x)))
    (hZ : ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X))
    (he : ∀ i, Negligible L u c (fun a => M.chart j (b a) i - M.chart j (y a) i)) :
    ∃ (w : ℕ → X) (N : ℕ), Tendsto (M.point ∘ w) (L : Filter ℕ) (𝓝 (M.point x)) ∧
      (∀ i, Negligible L u g (fun a => M.chart j (w a) i - M.chart j (y a) i)) ∧
      ∀ᶠ a in (L : Filter ℕ), w a ∈ (Z a : Set X) ∧ M.rep (w a) j ≠ 0 ∧
        M.pointsOf w a ∈ M.chartBounded (u a ^ N) := by
  classical
  have hg : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop := ⟨(Nat.cast_nonneg c).trans hc,hu⟩
  have he' : NegligibleNorm L u c (fun a => M.chart j (b a) - M.chart j (y a)) :=
    (negligibleNorm_vec ⟨Nat.cast_nonneg c,hu⟩).mpr he
  have hchart (v : ℕ → X) (hv : Tendsto (M.point ∘ v) (L : Filter ℕ) (𝓝 (M.point x))) :
      ∀ᶠ a in (L : Filter ℕ), M.rep (v a) j ≠ 0 ∧ ‖M.chart j (v a)‖ ≤ u a := by
    have hh := (M.continuousAt_chart hj).tendsto.comp hv
    filter_upwards [hv.eventually ((M.isOpen_points_chart j).mem_nhds hj),
      hh.norm.eventually (gt_mem_nhds (lt_add_one ‖M.chart j x‖)),
      (tendsto_natCast_atTop_atTop.comp hu).eventually (eventually_ge_atTop (‖M.chart j x‖+1))]
      with a hj h₁ h₂
    exact ⟨hj,h₁.le.trans h₂⟩
  obtain ⟨m,N,hm,hd⟩ := exists_rounding_bits hu hc
  let P (a : ℕ) (v : Vec n) := (∀ p ∈ M.chartIdeal j (Z a : Set X), eval v p = 0) ∧
    dist v (M.chart j (y a)) ≤ 2*n*(2/(2:ℝ)^(m a)) ∧
    Locus.ArithmeticCost v (u a^c) (u a^c*(3*m a+2))
  have hv : ∀ᶠ a in (L : Filter ℕ), ∃ v, P a v := by
    filter_upwards [hb,hd,hZ,hchart b ht,hchart y hy,he'.eventually_half_exp hu le_rfl]
      with a hb hd hZ hb' hy' he
    exact hb.2 j hb'.1 hb'.2 _ hZ hy'.1 (by rw [dist_comm,dist_eq_norm]; exact he) _ hd.1
      ((add_le_add_left hy'.2 1).trans hd.2.1)
  let v := fun a => if h : ∃ v, P a v then h.choose else 0
  have hp : ∀ᶠ a in (L : Filter ℕ), P a (v a) := hv.mono fun a h => by
    simpa only [v,dif_pos h] using h.choose_spec
  have hs : NegligibleNorm L u g (fun a => v a - M.chart j (y a)) := by
    apply (hm (2*n) (by positivity)).of_le
    filter_upwards [hp] with a hp
    rw [← dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hp.2.1
  have hv' : Tendsto v (L : Filter ℕ) (𝓝 (M.chart j x)) := by
    have h' : Tendsto (M.chart j ∘ y) (L : Filter ℕ) (𝓝 (M.chart j x)) := (M.continuousAt_chart hj).tendsto.comp hy
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using (hs.tendsto_zero hg).add h'
  let Q (a : ℕ) (w : X) := w ∈ (Z a : Set X) ∧ M.rep w j ≠ 0 ∧ M.chart j w = v a
  have hj' : ∃ y ∈ (whole X : Set X), M.rep y j ≠ 0 := ⟨x,mem_univ _,hj⟩
  have hw : ∀ᶠ a in (L : Filter ℕ), ∃ w, Q a w := by
    filter_upwards [hp,hv'.eventually (M.eventually_affinePiece j (whole X) hj' hj)] with a hp hh
    have h : v a ∈ PrimeChart.locus (M.chartPrime j (whole X) hj') := by
      intro p h
      exact hp.1 p ((M.mem_chartIdeal _ _ _).mpr fun y _ hy =>
        (M.mem_chartPrime _ _ _ _).mp h y (mem_univ _) hy)
    obtain ⟨w,_,hj,he⟩ := hh h
    exact ⟨w,mem_of_chartIdeal hj (he.symm ▸ hp.1),hj,he⟩
  let w := fun a => if h : ∃ w, Q a w then h.choose else x
  have hq : ∀ᶠ a in (L : Filter ℕ), Q a (w a) := hw.mono fun a h => by
    simpa only [w,dif_pos h] using h.choose_spec
  refine ⟨w,N,M.tendsto_point_of_chart hj (hq.mono fun _ h => h.2.1)
    (hv'.congr' (hq.mono fun _ h => h.2.2.symm)),fun i => ?_,?_⟩
  · apply ((negligibleNorm_vec hg).mp hs i).congr
    filter_upwards [hq] with a h
    rw [h.2.2]
    rfl
  filter_upwards [hp,hq,hd] with a hp hq hd
  exact ⟨hq.1,hq.2.1,M.chartBounded_mono hd.2.2 (M.point_chartBounded_of_cost hq.2.1 (hq.2.2.symm ▸ hp.2.2))⟩

end
end ZilberPink.Coordinates.ProjectiveModel
