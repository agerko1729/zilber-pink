import ZilberPink.ClosedFamilyGaugeContraction
import ZilberPink.ClosedFamilyGaugeLimit
import ZilberPink.ClosedFamilyGaugeKernel

/-! Weil metrics with bounded deck action have bounded representatives under the real centralizer. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {α : Type} {L : Ultrafilter α} {H : α → Mat r} {S : Set (Mat r)}

private theorem blow_up {W : α → Mat r}
    (h : ¬∃ C : ℝ, ∀ᶠ i in (L : Filter α), ‖W i‖ ≤ C) :
    ∃ (d : α → ℝ) (Y : Mat r), (∀ i, 0 ≤ d i) ∧ Tendsto d (L : Filter α) (𝓝 0) ∧
      Tendsto (fun i => d i • W i) (L : Filter α) (𝓝 Y) ∧ Y ≠ 0 := by
  have hu : Tendsto (fun i => ‖W i‖) (L : Filter α) atTop := by
    apply tendsto_atTop.mpr
    intro C
    have hn : ¬∀ᶠ i in (L : Filter α), ‖W i‖ ≤ C := fun hc => h ⟨C,hc⟩
    exact (Ultrafilter.eventually_not.mpr hn).mono fun i hi => le_of_not_ge hi
  let d := fun i => ‖W i‖⁻¹
  let X := fun i => d i • W i
  have hn : ∀ᶠ i in (L : Filter α), ‖X i‖=1 := by
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    simp only [X,d,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi),inv_mul_cancel₀ hi.ne']
  have hb : ∀ᶠ i in (L : Filter α), X i ∈ Metric.closedBall 0 1 :=
    hn.mono fun i hi => mem_closedBall_zero_iff.mpr hi.le
  obtain ⟨Y,_,ht⟩ := (isCompact_closedBall (0:Mat r) 1).ultrafilter_le_nhds (L.map X) (le_principal_iff.mpr hb)
  change Tendsto X (L : Filter α) (𝓝 Y) at ht
  have hy : ‖Y‖ = 1 := tendsto_nhds_unique (ht.norm.congr' hn) tendsto_const_nhds
  exact ⟨d,Y,fun i => inv_nonneg.mpr (norm_nonneg _),tendsto_inv_atTop_zero.comp hu,ht,by intro h; simp [h] at hy⟩

private theorem entry_le (T : Mat r) (i j : Fin r) : ‖T i j‖ ≤ ‖T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Energy.Dirichlet.TraceDistance.norm_sq,← Energy.Hermitian.frobeniusSq_trace]
  exact Finset.single_le_sum (f := fun p : Fin r × Fin r => ‖T p.1 p.2‖^2) (fun _ _ => _root_.sq_nonneg _)
    (Finset.mem_univ (i,j))

theorem bounded_of_minimum (hs : HasProjections S) (hf : PreservesForm S Q)
    (hp : ∀ᶠ i in (L : Filter α), Polarized w a Q (H i))
    (hb : ∀ T ∈ S, Bound (L : Filter α) w a Q H T)
    (hm : ∀ᶠ i in (L : Filter α), WeakMinimum S Q (weilForm w a Q (H i))) :
    Bounded (L : Filter α) w a Q H := by
  have ht : ∃ C : ℝ, ∀ᶠ i in (L : Filter α), ‖weilForm w a Q (H i)‖ ≤ C := by
    by_contra h
    obtain ⟨d,Y,hd,hz,ht,hn⟩ := blow_up h
    obtain ⟨i,hB⟩ := hp.exists
    obtain ⟨hr,hy⟩ := real_symmetric_limit hp ht
    obtain ⟨T,hT,hlt⟩ := exists_contracting_gauge hB hs hf hr hy (isotropic_limit hp hz ht)
      (fun A hA => (hb A hA).limit_kernel hp (.of_forall hd) ht) hn
    exact (minimum_limit hm hz ht hT).not_gt hlt
  obtain ⟨C,hC⟩ := ht
  refine ⟨max C 0,le_max_right ..,hC.mono fun i hi j => ?_⟩
  exact (Complex.re_le_norm _).trans ((entry_le _ _ _).trans (hi.trans (le_max_left ..)))

end
end ZilberPink.Coordinates.ClosedFamily
