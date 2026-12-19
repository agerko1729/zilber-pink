import ZilberPink.DirichletFamily
import ZilberPink.DirichletStokes

/-!
# Vanishing of the integrated divergence terms

A fixed boundary trace kills both parameter velocities,
their covariant acceleration and the parameter derivatives
of the scalar fields paired with those velocities.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {K : Set ℂ} {t z : ℂ} {F : Point → ℂ}

theorem total_spa_zero (hk : IsCompact K) (hb : volume (frontier K) = 0)
    (hf : Along K F t) (hz : ∀ z ∈ frontier K, F (t,z) = 0) (v : ℂ × ℂ) :
    total K (W (spa v) F) t = 0 := by
  rw [total,show (∫ y in K, W (spa v) F (t,y)) = ∫ y in K, W v (fun w => F (t,w)) y from
    setIntegral_congr_fun hk.isClosed.measurableSet fun y hy => W_spa (hf y hy) v]
  exact integral_W_zero hk hb (fun y hy => (hf y hy).spa) hz v

theorem W_par_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    {f : Point → G} {c : G} (h : Smooth f (t,z)) (hz : ∀ᶠ s in 𝓝 t, f (s,z) = c) (v : ℂ × ℂ) :
    W (par v) f (t,z) = 0 := by
  rw [W_par h,W_congr v hz,W_const]

theorem speed_par_zero {H : Point → Mat r} (h : MetricGerm H (t,z)) (he : ∀ᶠ s in 𝓝 t, H (s,z) = H (t,z))
    (v : ℂ × ℂ) : ∀ᶠ s in 𝓝 t, speed H (par v) (s,z) = 0 := by
  have hh : ContinuousAt (fun s : ℂ => (s,z)) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hh.tendsto.eventually h.near,eventually_eventually_nhds.mpr he] with s hs he'
  rw [speed,Pi.mul_apply,W_par_zero hs.smooth he' v,mul_zero]

namespace Family

variable (P : Family r K t)

theorem boundary_A (hz : z ∈ frontier K) : ∀ᶠ s in 𝓝 t, P.A (s,z) = 0 := by
  have h := speed_par_zero (P.metric z (P.compact.isClosed.frontier_subset hz)) (P.boundary z hz) hol
  filter_upwards [h] with s hs
  change trPair (speed (P.H z) (par hol) (s,z)) _ = 0
  rw [hs,zero_trPair]

theorem boundary_B (hz : z ∈ frontier K) : ∀ᶠ s in 𝓝 t, P.B (s,z) = 0 := by
  have h := speed_par_zero (P.metric z (P.compact.isClosed.frontier_subset hz)) (P.boundary z hz) hol
  filter_upwards [h] with s hs
  change trPair _ (speed (P.H z) (par hol) (s,z)) = 0
  rw [hs,trPair_zero]

theorem boundary_C (hz : z ∈ frontier K) : P.C (t,z) = 0 := by
  have h := P.metric z (P.compact.isClosed.frontier_subset hz)
  have he := speed_par_zero h (P.boundary z hz) hol
  change trPair _ (cov (P.H z) (bar (par hol)) (speed (P.H z) (par hol)) (t,z)) = 0
  rw [cov_apply,bar_par,W_par_zero (h.speed (par hol)) he,he.self_of_nhds,mul_zero,zero_mul,sub_zero,
    smul_zero,add_zero,trPair_zero]

theorem A_zero : total K (W Z P.A) t = 0 :=
  total_spa_zero P.compact P.null P.A_smooth (fun _ hz => (P.boundary_A hz).self_of_nhds) hol

theorem B_zero : total K (W (bar Z) P.B) t = 0 := by
  rw [Z,bar_spa]
  exact total_spa_zero P.compact P.null P.B_smooth (fun _ hz => (P.boundary_B hz).self_of_nhds) _

theorem C_zero : total K (W (bar Z) P.C) t = 0 := by
  rw [Z,bar_spa]
  exact total_spa_zero P.compact P.null P.C_smooth (fun _ hz => P.boundary_C hz) _

theorem WA_zero : total K (W Z (W (bar T) P.A)) t = 0 := by
  rw [T,bar_par]
  exact total_spa_zero P.compact P.null (P.A_smooth.W _) (fun z hz =>
    W_par_zero (P.A_smooth z (P.compact.isClosed.frontier_subset hz)) (P.boundary_A hz) _) hol

theorem WB_zero : total K (W (bar Z) (W (bar T) P.B)) t = 0 := by
  rw [T,bar_par,Z,bar_spa]
  exact total_spa_zero P.compact P.null (P.B_smooth.W _) (fun z hz =>
    W_par_zero (P.B_smooth z (P.compact.isClosed.frontier_subset hz)) (P.boundary_B hz) _) _

end Family

end
end ZilberPink.Energy.Dirichlet
