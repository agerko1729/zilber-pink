import ZilberPink.DirichletTruncation
import ZilberPink.DirichletBoundary

/-!
# The tension term for a nonstationary metric
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {t z : ℂ} {H : Point → Mat r}

def tension (H : ℂ → Mat r) := cov H (bar hol) (speed H hol)

theorem MetricGerm.tension {G : ℂ → Mat r} (h : MetricGerm G z) : Smooth (tension G) z :=
  h.cov _ (h.speed _)

theorem speed_slice (h : MetricGerm H (t,z)) (v : ℂ × ℂ) :
    speed H (spa v) (t,z) = speed (fun w => H (t,w)) v z := by
  simp only [speed,Pi.mul_apply,Pi.inv_apply,W_spa h.smooth]

theorem tension_slice (h : MetricGerm H (t,z)) :
    cov H (bar Z) (speed H Z) (t,z) = tension (fun w => H (t,w)) z := by
  have ht : ContinuousAt (fun w => (t,w)) z := continuousAt_const.prodMk continuousAt_id
  have he : (fun w => speed H (spa hol) (t,w)) =ᶠ[𝓝 z] speed (fun w => H (t,w)) hol :=
    (ht.tendsto.eventually h.near).mono fun _ hh => speed_slice hh hol
  rw [tension,cov_apply,cov_apply,Z,bar_spa,W_spa (h.speed _),W_congr _ he,speed_slice h,speed_slice h]

theorem W_area_tension (h : MetricGerm H (t,z)) :
    W T (area H Z) (t,z) = W Z (fluxA H T Z) (t,z) + W (bar Z) (fluxB H T Z) (t,z) -
      2 * trPair (tension (fun w => H (t,w)) z) (speed H T (t,z)) := by
  rw [area,W_speed_current_expand h,fluxA,fluxB,W_current H (bar Z) (h.speed Z) (h.speed T),tension_slice h]
  ring

def flatEnergy (K : Set ℂ) (H : Point → Mat r) (s : ℂ) : ℝ :=
  ∫ z in K, Hermitian.density (fun w => H (s,w)) z

theorem complex_flatEnergy {K : Set ℂ} (hk : IsCompact K) (hm : ∀ z ∈ K, MetricGerm H (t,z)) :
    (fun s => (flatEnergy K H s:ℂ)) =ᶠ[𝓝 t] total K (area H Z) := by
  have hs : ∀ᶠ s in 𝓝 t, ∀ z ∈ K, MetricGerm H (s,z) := by
    apply hk.eventually_forall_of_forall_eventually
    exact fun z hz => (hm z hz).near
  filter_upwards [hs] with s hs
  have he (z : ℂ) (hz : z ∈ K) : (Hermitian.density (fun w => H (s,w)) z : ℂ) = area H Z (s,z) := by
    have h := hs z hz
    have hd := dual_speed h Z
    have ha : star (area H Z (s,z)) = area H Z (s,z) := (hd.pair (hd.symm h.positive.self_of_nhds.isHermitian) h.unit).symm
    rw [← Complex.conj_eq_iff_re.mp ha,← area_eq_density h.spa,area,area,current,current,Z,bar_spa,
      speed_slice h,speed_slice h]
  unfold flatEnergy total
  calc
    _ = ∫ z in K, (Hermitian.density (fun w => H (s,w)) z : ℂ) := integral_ofReal.symm
    _ = _ := setIntegral_congr_fun hk.isClosed.measurableSet he

end
end ZilberPink.Energy.Dirichlet
