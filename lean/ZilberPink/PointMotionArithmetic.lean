import ZilberPink.PointMotionDisk
import ZilberPink.PointMotionDisplaced

/-!
# Polynomial-cost points at negligible disk distance

The order of rounding can be chosen high enough to compensate
for the shrinking radius of the local section.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {M} [IrreducibleSpace X] {b y : ℕ → X} {c : ℕ} {C g : ℝ}

private theorem square_radius {κ : ℕ} (hκ : 0 < κ) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), Real.exp (-((u a ^ (κ*3) : ℕ):ℝ)) ≤ fineRadius u κ a * fineRadius u κ a := by
  filter_upwards [(tendsto_fineScale hu (show 0 < (κ:ℝ) by exact_mod_cast hκ)).eventually (eventually_ge_atTop 2)]
    with a ha
  let v := fineScale u κ a
  have hp : 0 < v := lt_of_lt_of_le zero_lt_two ha
  have he : (↑(u a^(κ*3)) : ℝ) = v^3 := by rw [Nat.cast_pow,pow_mul]; simp [v,fineScale]
  rw [he,fineRadius,← Real.exp_add,Real.exp_le_exp]
  change -v^3 ≤ -v*Real.log v + -v*Real.log v
  have h := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) hp.le
  have hh := mul_le_mul_of_nonneg_right (show 2 ≤ v from ha) (sq_nonneg v)
  nlinarith only [h,hh]

theorem exists_arithmetic_disk (hM : M.StableOverAlgebraics)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hc : (c:ℝ) ≤ g)
    (hb : ∀ᶠ a in (L : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a ^ c) (b a))
    (ht : ∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0 ∧ ‖M.chart j (b a)‖ ≤ C)
    (hy : ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible L u c (fun a => M.chart j (b a) i - M.chart j (y a) i)) :
    ∃ (w : ℕ → X) (t : ℕ → ℝ) (N : ℕ), NegligibleNorm L u g t ∧
      ∀ᶠ a in (L : Filter ℕ), w a ∈ (Z a : Set X) ∧ M.pointsOf w a ∈ M.chartBounded (u a ^ N) ∧
        0 < t a ∧ ∃ f : ℂ → X, f 0 = y a ∧ f (t a:ℂ) = w a ∧ ∀ z ∈ Metric.ball 0 1, M.HolomorphicCurveAt f z := by
  have hg : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop := ⟨(Nat.cast_nonneg c).trans hc,hu⟩
  obtain ⟨κ,hκ⟩ := exists_nat_gt g
  have hp : 0 < κ := by exact_mod_cast hg.1.trans_lt hκ
  obtain ⟨hs,hm,_⟩ := exists_arithmetic_displacement_stable hM hu hc hb ht hy he
  have hκ' : (c:ℝ) ≤ (κ*3:ℕ) := (hc.trans hκ.le).trans (by exact_mod_cast (show κ ≤ κ*3 by omega))
  obtain ⟨_,_,w,N,hn,hw⟩ := exists_arithmetic_displacement_stable hM hu hκ' hb ht hy he
  have hn' : NegligibleNorm L u (κ*3:ℕ) (fun a => M.chart j (w a) - M.chart j (y a)) :=
    (negligibleNorm_vec ⟨Nat.cast_nonneg _,hu⟩).mpr hn
  let t := fineRadius u κ
  have hneg : NegligibleNorm L u g t := by simpa only [one_mul] using negligible_fineRadius hg hκ 1
  refine ⟨w,t,N,hneg,?_⟩
  filter_upwards [hw,(hneg.tendsto_zero hg).eventually (gt_mem_nhds zero_lt_one),square_radius hp hu,
    hn'.eventually_half_exp hu le_rfl,hs.exists_holomorphic_disks hM hg hm hκ] with a hw ht ht' hd hf
  have hpos : 0 < t a := Real.exp_pos _
  refine ⟨hw.1,hw.2.2,hpos,hf _ hw.1 hw.2.1 _ hpos ht ?_⟩
  rw [dist_eq_norm]
  exact hd.trans_le ((half_le_self (Real.exp_pos _).le).trans ht')


end
end ZilberPink.Coordinates.ProjectiveModel
