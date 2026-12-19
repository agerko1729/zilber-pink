import ZilberPink.ZLNormalize

/-!
# Negligible displacements in a fixed analytic chart
-/

namespace ZilberPink.Precision

open Filter Coordinates
open scoped Topology

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} {n m : ℕ} {x y : ℕ → Vec n} {p : Vec n}

theorem tendsto_of_negligible_coords (hu : 0 ≤ g ∧ Tendsto u l atTop) (hx : Tendsto x l (𝓝 p))
    (he : ∀ i, Negligible l u g (fun a => x a i - y a i)) : Tendsto y l (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_pi_nhds.mp hx i).sub ((he i).tendsto_zero hu)

theorem negligible_analytic_coords (hu : 0 ≤ g ∧ Tendsto u l atTop) (hx : Tendsto x l (𝓝 p))
    (he : ∀ i, Negligible l u g (fun a => x a i - y a i)) {f : Vec n → Vec m}
    (hf : AnalyticAt ℂ f p) (i : Fin m) : Negligible l u g (fun a => f (x a) i - f (y a) i) := by
  have hy := tendsto_of_negligible_coords hu hx he
  obtain ⟨K,U,hU,hK⟩ := (hf.contDiffAt : ContDiffAt ℂ 1 f p).exists_lipschitzOnWith
  have hn := Negligible.sum hu Finset.univ (fun j _ => (he j).norm)
  apply ((moderate_const hu ((K : ℝ) : ℂ)).mul_negligible hu hn).of_norm_le
  filter_upwards [hx.eventually hU,hy.eventually hU] with a ha hb
  have hd : ‖x a - y a‖ ≤ ∑ j, ‖x a j - y a j‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have ht := hK.dist_le_mul _ ha _ hb
  rw [dist_eq_norm,dist_eq_norm] at ht
  simp only [norm_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ ∑ j, ‖x a j - y a j‖ by positivity),abs_of_nonneg K.coe_nonneg]
  exact (norm_le_pi_norm (f (x a) - f (y a)) i).trans (ht.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg))

end ZilberPink.Precision
