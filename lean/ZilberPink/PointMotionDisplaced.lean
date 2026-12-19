import ZilberPink.PointMotionBoundary
import ZilberPink.AAQBase

/-!
# Arithmetic approximations in a bounded projective chart

No compactness of the base or interior limit is needed.
The precision of the displacement can be increased after
choosing the separated sheets.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {M} [IrreducibleSpace X] {b y : ℕ → X} {c : ℕ} {C g : ℝ}

theorem exists_arithmetic_displacement_stable (hM : M.StableOverAlgebraics)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hc : (c:ℝ) ≤ g)
    (hb : ∀ᶠ a in (L : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a ^ c) (b a))
    (ht : ∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0 ∧ ‖M.chart j (b a)‖ ≤ C)
    (hy : ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible L u c (fun a => M.chart j (b a) i - M.chart j (y a) i)) :
    M.BaseSamples L u g j Z y ∧ (∀ i, Moderate L u g (fun a => M.chart j (y a) i)) ∧
    ∃ (w : ℕ → X) (N : ℕ), (∀ i, Negligible L u g (fun a => M.chart j (w a) i - M.chart j (y a) i)) ∧
      ∀ᶠ a in (L : Filter ℕ), w a ∈ (Z a : Set X) ∧ M.rep (w a) j ≠ 0 ∧
        M.pointsOf w a ∈ M.chartBounded (u a ^ N) := by
  classical
  have hc' : 0 ≤ (c:ℝ) ∧ Tendsto u (L : Filter ℕ) atTop := ⟨Nat.cast_nonneg c,hu⟩
  have hg : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop := ⟨hc'.1.trans hc,hu⟩
  have he' : NegligibleNorm L u c (fun a => M.chart j (b a) - M.chart j (y a)) :=
    (negligibleNorm_vec hc').mpr he
  have ht' : ∀ᶠ a in (L : Filter ℕ), ‖M.chart j (y a)‖ ≤ C+1 := by
    filter_upwards [ht,(he'.tendsto_zero hc').norm.eventually (gt_mem_nhds (by simp : ‖(0 : Vec n)‖ < 1))]
      with a ht he
    have hn := norm_sub_le (M.chart j (b a)) (M.chart j (b a) - M.chart j (y a))
    rw [sub_sub_cancel] at hn
    exact hn.trans (add_le_add ht.2 he.le)
  have hm (i) : Moderate L u c (fun a => M.chart j (b a) i) := by
    apply (moderate_const hc' (C:ℂ)).of_norm_le
    filter_upwards [ht] with a ht
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (ht.2.trans (le_abs_self _))
  have hm' (i) : Moderate L u g (fun a => M.chart j (y a) i) := by
    apply (moderate_const hg (↑(C+1):ℂ)).of_norm_le
    filter_upwards [ht'] with a ht
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (ht.trans (le_abs_self _))
  have hb' : ∀ᶠ a in (L : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (b a) :=
    hb.mono fun _ h => by rw [← Nat.cast_pow]; exact h.1
  have hbase := (baseSamples_of_separated hu hb' (ht.mono fun _ h => h.1)).move hc' hc hm hy he
  refine ⟨hbase,hm',?_⟩
  obtain ⟨m,N,hm,hd⟩ := exists_rounding_bits hu hc
  let P (a : ℕ) (v : Vec n) := (∀ p ∈ M.chartIdeal j (Z a : Set X), eval v p = 0) ∧
    dist v (M.chart j (y a)) ≤ 2*n*(2/(2:ℝ)^(m a)) ∧
    Locus.ArithmeticCost v (u a^c) (u a^c*(3*m a+2))
  have hv : ∀ᶠ a in (L : Filter ℕ), ∃ v, P a v := by
    filter_upwards [hb,hd,hy,ht,ht',
      (tendsto_natCast_atTop_atTop.comp hu).eventually (eventually_ge_atTop (C+1)),he'.eventually_half_exp hu le_rfl]
      with a hb hd hZ hb' hy' hu he
    exact hb.2 j hb'.1 (hb'.2.trans ((le_add_of_nonneg_right zero_le_one).trans hu)) _ hZ.1 hZ.2 (by rw [dist_comm,dist_eq_norm]; exact he) _ hd.1
      ((add_le_add_left (hy'.trans hu) 1).trans hd.2.1)
  let v := fun a => if h : ∃ v, P a v then h.choose else 0
  have hp : ∀ᶠ a in (L : Filter ℕ), P a (v a) := hv.mono fun a h => by
    simpa only [v,dif_pos h] using h.choose_spec
  have hs : NegligibleNorm L u g (fun a => v a - M.chart j (y a)) := by
    apply (hm (2*n) (by positivity)).of_le
    filter_upwards [hp] with a hp
    rw [← dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hp.2.1
  let Q (a : ℕ) (w : X) := w ∈ (Z a : Set X) ∧ M.rep w j ≠ 0 ∧ M.chart j w = v a
  obtain ⟨a,ha⟩ := hy.exists
  have hj : ∃ y ∈ (whole X : Set X), M.rep y j ≠ 0 := ⟨y a,mem_univ _,ha.2⟩
  have hl : ∀ᶠ a in (L : Filter ℕ), v a ∈ PrimeChart.locus (M.chartPrime j (whole X) hj) := by
    filter_upwards [hp] with a hp p ht
    exact hp.1 p ((M.mem_chartIdeal _ _ _).mpr fun y _ hy =>
      (M.mem_chartPrime _ _ _ _).mp ht y (mem_univ _) hy)
  have he' (i) : Negligible L u g (fun a => M.chart j (y a) i - v a i) := by
    simpa only [Pi.sub_apply,neg_sub] using ((negligibleNorm_vec hg).mp hs i).neg
  have hw : ∀ᶠ a in (L : Filter ℕ), ∃ w, Q a w := by
    filter_upwards [hp,hbase.near_affinePiece hM hg hm' hj hl he'] with a hp hh
    obtain ⟨w,_,hj,he⟩ := hh
    exact ⟨w,mem_of_chartIdeal hj (he.symm ▸ hp.1),hj,he⟩
  let w := fun a => if h : ∃ w, Q a w then h.choose else y a
  have hq : ∀ᶠ a in (L : Filter ℕ), Q a (w a) := hw.mono fun a h => by
    simpa only [w,dif_pos h] using h.choose_spec
  refine ⟨w,N,fun i => ?_,?_⟩
  · apply ((negligibleNorm_vec hg).mp hs i).congr
    filter_upwards [hq] with a h
    rw [h.2.2]
    rfl
  filter_upwards [hp,hq,hd] with a hp hq hd
  exact ⟨hq.1,hq.2.1,M.chartBounded_mono hd.2.2 (M.point_chartBounded_of_cost hq.2.1 (hq.2.2.symm ▸ hp.2.2))⟩

end
end ZilberPink.Coordinates.ProjectiveModel
