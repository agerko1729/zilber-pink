import ZilberPink.PointMotionArithmetic

/-!
# A bounded chart for a moving pair of samples
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {M} {b y : ℕ → X} {g : ℝ}

theorem exists_bounded_displacement (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hb : ∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0 ∧ M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible L u g (fun a => M.chart j (b a) i - M.chart j (y a) i)) :
    ∃ k : Fin n, (∀ᶠ a in (L : Filter ℕ), M.rep (b a) k ≠ 0 ∧ ‖M.chart k (b a)‖ ≤ 1 ∧ M.rep (y a) k ≠ 0) ∧
      ∀ i, Negligible L u g (fun a => M.chart k (b a) i - M.chart k (y a) i) := by
  classical
  have hx : ∀ᶠ a in (L : Filter ℕ), ∃ k, M.rep (b a) k ≠ 0 ∧ ‖M.chart k (b a)‖ ≤ 1 ∧ 1 ≤ ‖M.chart j (b a) k‖ := by
    filter_upwards [hb] with a ha
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖M.rep (b a) i‖) ⟨j,Finset.mem_univ _⟩
    have hj := norm_pos_iff.mpr ha.1
    have hp := hj.trans_le (hk j (Finset.mem_univ _))
    refine ⟨k,norm_pos_iff.mp hp,(pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_),?_⟩
    · rw [chart,norm_div,div_le_one hp]; exact hk _ (Finset.mem_univ _)
    rw [chart,norm_div,le_div_iff₀ hj,one_mul]; exact hk _ (Finset.mem_univ _)
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp hx
  have hz : ∀ᶠ a in (L : Filter ℕ), 1/2 < ‖M.chart j (y a) k‖ := by
    filter_upwards [hk,((he k).tendsto_zero hu).norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1/2))]
      with a hk ht
    linarith [norm_sub_norm_le (M.chart j (b a) k) (M.chart j (y a) k),hk.2.2]
  have hy : ∀ᶠ a in (L : Filter ℕ), M.rep (y a) k ≠ 0 := by
    filter_upwards [hz] with a hz he
    rw [chart,he,zero_div,norm_zero] at hz
    linarith
  refine ⟨k,(hk.and hy).mono fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩,fun i => ?_⟩
  have ht : Moderate L u g (fun a => M.chart k (b a) i) := by
    apply (moderate_const hu 1).of_norm_le
    filter_upwards [hk] with a hk
    simpa only [norm_one] using (norm_le_pi_norm (M.chart k (b a)) i).trans hk.2.1
  have hi : Moderate L u g (fun a => (M.chart j (y a) k)⁻¹) := by
    apply (moderate_const hu 2).of_norm_le
    filter_upwards [hz] with a hz
    rw [norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) hz.le
  apply (((he i).sub hu (ht.mul_negligible hu (he k))).mul_moderate hu hi).congr
  filter_upwards [hb,hk,hy] with a hb hk hy
  simp only [chart]
  field_simp [hb.1,hb.2,hk.1,hy]
  ring


end
end ZilberPink.Coordinates.ProjectiveModel
