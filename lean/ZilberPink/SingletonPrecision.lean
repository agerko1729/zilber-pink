import ZilberPink.SingletonResidue

/-!
# Comparison at adjacent integer scales

The scale may vary depending on an ultrafilter. The uniform
separation bound for the model lets us lower the required
precision again when a displaced locus is a singleton.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {j : Fin n} {y b : ℕ → X}

variable {x : X} {c : ℕ}

/-- A bounded arithmetic singleton approximating a given chart value. -/
def Approximates (M : ProjectiveModel X n) (j : Fin n) (x : X) (c a : ℕ) (w : X) : Prop :=
  M.rep w j ≠ 0 ∧ (letI := M.t1; ZilberPink.point w ∈ M.chartBounded a) ∧
    ∀ i, ‖M.chart j x i - M.chart j w i‖ ≤ Real.exp (-((a : ℝ)^(c+1)))

omit [IrreducibleSpace X] in
theorem approximates_negligible {l : Filter ℕ}
    (h : ∀ᶠ a in l, M.Approximates j x c a (b a)) (i : Fin n) :
    Negligible l id c (fun a => M.chart j x i - M.chart j (b a) i) := by
  refine ⟨(↑(c+1) : ℝ),by exact_mod_cast Nat.lt_succ_self c,?_⟩
  simpa only [id_eq,Real.rpow_natCast] using h.mono (fun _ ha => ha.2.2 i)

omit [IrreducibleSpace X] in
theorem BaseLocus.approximates (B : BaseLocus (M := M) I id j (M.pointsOf b) b)
    (he : B.Y =ᶠ[(I : Filter ℕ)] M.pointsOf b) (hM : M.StableOverAlgebraics)
    (hI : (I : Filter ℕ) ≤ atTop) (hg : (↑(c+1) : ℝ) ≤ g)
    (hb : M.BaseSamples I id g j (M.pointsOf b) b)
    (hc : ∀ i, Negligible I id g (fun a => M.chart j x i - M.chart j (b a) i)) :
    ∀ᶠ a in (I : Filter ℕ), M.Approximates j x c a (b a) ∧ M.Approximates j x c (a-1) (b a) := by
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hI
  obtain ⟨hs,hd⟩ := B.small hb hu hM
  have hw (i : Fin n) : ∀ᶠ a in (I : Filter ℕ),
      ‖M.chart j x i - M.chart j (b a) i‖ ≤ Real.exp (-((a : ℝ)^(c+1))) := by
    obtain ⟨r,hr,hr'⟩ := hc i
    filter_upwards [hu.eventually (eventually_ge_atTop 1),hr'] with a ha h
    refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (hg.trans hr.le)
  filter_upwards [he,hs 2,hd,hb.mem,eventually_all.mpr hw,hu.eventually (eventually_ge_atTop 2)]
    with a he hs hd hj hw ha
  change M.chartCost (B.Y a)^2 ≤ a at hs
  change 2 ≤ a at ha
  have ht : M.chartCost (B.Y a) < a := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (le_of_not_gt hn) 2
    nlinarith only [hs,hh,ha]
  rw [he] at ht hd
  refine ⟨⟨hj.2,(M.chartCost_le_iff hd _).mp ht.le,hw⟩,
    hj.2,(M.chartCost_le_iff hd _).mp (Nat.le_sub_one_of_lt ht),fun i => (hw i).trans ?_⟩
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le _ _)) _))

theorem BaseLocus.unique_approximation (B : BaseLocus (M := M) I id j (M.pointsOf b) b)
    (he : B.Y =ᶠ[(I : Filter ℕ)] M.pointsOf b) (hM : M.StableOverAlgebraics)
    (hs : ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∃ x, M.SeparatedTests Y k ((k : ℝ)^c) x)
    (hI : (I : Filter ℕ) ≤ atTop)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.Approximates j x c a (b a))
    (hy : ∀ᶠ a in (I : Filter ℕ), M.Approximates j x c a (y a)) :
    y =ᶠ[(I : Filter ℕ)] b := by
  have hu : 0 ≤ (c : ℝ) ∧ Tendsto id (I : Filter ℕ) atTop := ⟨Nat.cast_nonneg _,tendsto_id.mono_left hI⟩
  have ht : Tendsto (M.chart j ∘ b) (I : Filter ℕ) (𝓝 (M.chart j x)) :=
    tendsto_of_negligible_coords hu tendsto_const_nhds (approximates_negligible hb)
  apply B.residue_of_singleton he hM hu
    (baseSamples_of_bounded_points hs hu.2 (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1))
    (baseSamples_of_bounded_points hs hu.2 (hy.mono fun _ h => h.1) (hy.mono fun _ h => h.2.1))
    (fun i => Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp ht i))
  intro i
  simpa only [sub_sub_sub_cancel_left] using (approximates_negligible hy i).sub hu (approximates_negligible hb i)

end ZilberPink.Coordinates.ProjectiveModel
