import ZilberPink.PointMotionBoundary
import ZilberPink.ZNCurve

/-!
# Joining close chart points on a holomorphic disk

A full fine sheet provides the disk in the ambient base.
The image need not lie in the original sampled subvariety.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


open Metric Locus

variable {M} [IrreducibleSpace X] {y : ℕ → X} {g : ℝ}
    (h : M.BaseSamples L u g j Z y) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => M.chart j (y a) i))

private theorem exists_line {d : ℕ} {x w : Vec n} (i : Fin d → Fin n) {R t : ℝ}
    (ht : 0 < t) (hd : dist w x < t * R) :
    ∃ b : ℂ → Vec d, b 0 = x ∘ i ∧ b (t:ℂ) = w ∘ i ∧
      AnalyticOnNhd ℂ b univ ∧ MapsTo b (ball 0 1) (ball (x ∘ i) R) := by
  let v := w ∘ i - x ∘ i
  have hv : ‖v‖ ≤ dist w x := by
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => norm_le_pi_norm (w-x) (i k)
  let b := fun z : ℂ => x ∘ i + (z / (t:ℂ)) • v
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨b,by simp [b],by simp [b,v,ht'],fun z _ => ?_,fun z hz => ?_⟩
  · exact analyticAt_const.fun_add ((analyticAt_id.div analyticAt_const ht').smul analyticAt_const)
  rw [mem_ball,dist_eq_norm,show b z - x ∘ i = (z / (t:ℂ)) • v from add_sub_cancel_left ..,
    norm_smul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_mul_eq_mul_div,div_lt_iff₀ ht,mul_comm R]
  rw [mem_ball,dist_zero_right] at hz
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt (hv.trans_lt hd)

include h hM hu hm in
theorem BaseSamples.exists_holomorphic_disks {κ : ℝ} (hκ : g < κ) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ (Z a : Set X), M.rep w j ≠ 0 → ∀ t : ℝ, 0 < t → t < 1 →
      dist (M.chart j w) (M.chart j (y a)) < t * fineRadius u κ a →
      ∃ f : ℂ → X, f 0 = y a ∧ f (t:ℂ) = w ∧ ∀ z ∈ ball 0 1, M.HolomorphicCurveAt f z := by
  classical
  obtain ⟨a,ha⟩ := h.mem.exists
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨y a,mem_univ _,ha.2⟩
  obtain ⟨B⟩ := h.exists_locus hu.2
  let N := B.N
  obtain ⟨i,hF⟩ := N.exists_fine_sheets hu hm h.gap
  have ht := h.ball_affinePiece hM hu hm hj (negligible_fineRadius hu hκ (2*dimension N.s))
  filter_upwards [h.mem,hF κ hκ,h.contained N,B.prime_ideal_eq_of_mem h.mem hu.2 hM,ht]
    with a ha hF hZ hP ht w hw hwj t hpos hone hd
  obtain ⟨F⟩ := hF
  obtain ⟨b,hb,hb',hana,hbnd⟩ := exists_line i hpos hd
  let v := F.lift ∘ b
  have hv₀ : v 0 = M.chart j (y a) := by rw [show v 0 = F.lift (b 0) from rfl,hb]; exact F.center
  have hv₁ : v (t:ℂ) = M.chart j w := by
    rw [show v (t:ℂ) = F.lift (b t) from rfl,hb']
    apply F.recovers _ _ ((N.equations_iff a _).mp (hZ hw hwj))
    apply mem_ball.mpr
    rw [← mul_assoc]
    exact hd.trans_le (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (dimension N.s)]) F.pos.le)
  have hh (z : ℂ) (hz : z ∈ ball 0 1) : ∃ x, M.rep x j ≠ 0 ∧ M.chart j x = v z := by
    have he := F.mem_locus (hbnd hz)
    have hm : v z ∈ PrimeChart.locus (M.chartPrime j (whole X) hj) := by
      intro p hp
      apply he p
      change p ∈ (B.N.prime a).asIdeal
      rw [hP,M.mem_chartIdeal]
      exact fun x _ hj' => (M.mem_chartPrime _ _ _ _).mp hp x (mem_univ _) hj'
    have hd := F.displacement (hbnd hz)
    rw [dist_comm] at hd
    obtain ⟨x,_,hx,he⟩ := ht _ hm hd
    exact ⟨x,hx,he⟩
  let f := fun z => if hz : z ∈ ball 0 1 then (hh z hz).choose else w
  have hf (z) (hz : z ∈ ball 0 1) : M.rep (f z) j ≠ 0 ∧ M.chart j (f z) = v z := by
    simpa only [f,dif_pos hz] using (hh z hz).choose_spec
  have hf₀ := hf 0 (mem_ball_self zero_lt_one)
  have hf₁ := hf (t:ℂ) (by simpa [abs_of_pos hpos] using hone)
  refine ⟨f,eq_of_chart_eq hf₀.1 ha.2 (hf₀.2.trans hv₀),eq_of_chart_eq hf₁.1 hwj (hf₁.2.trans hv₁),?_⟩
  intro z hz
  have he := (isOpen_ball.eventually_mem hz).mono fun z hz => hf z hz
  exact ⟨j,he.mono fun _ h => h.1,
    ((F.analytic _ (hbnd hz)).comp (hana z (mem_univ _))).congr (he.mono fun _ h => h.2.symm)⟩


end
end ZilberPink.Coordinates.ProjectiveModel
