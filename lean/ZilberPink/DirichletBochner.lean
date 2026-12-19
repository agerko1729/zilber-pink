import ZilberPink.DirichletHarmonicDivergence
import ZilberPink.DirichletReal

/-!
# Bochner identity on a flat complex line

Harmonicity cancels the differentiated tension. The
remaining terms are a covariant acceleration square
and a commutator square.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {H : ℂ → Mat r} {z : ℂ}

theorem MetricGerm.hermitianDensity (h : MetricGerm H z) : Smooth (Hermitian.density H) z := by
  have ha : Smooth (Dirichlet.area H hol) z := h.area hol
  have he : Hermitian.density H =ᶠ[𝓝 z] Complex.reCLM ∘ Dirichlet.area H hol :=
    h.near.mono fun _ k => (area_eq_density k).symm
  filter_upwards [ha,eventually_eventually_nhds.mpr he] with y hy hh
  exact (Complex.reCLM.contDiff.contDiffAt.comp y hy).congr_of_eventuallyEq hh

private theorem comm_pair (A B : Mat r) :
    trPair (bracket (bracket B A) A) B = -trPair (bracket B A) (bracket B A) := by
  rw [trPair_bracket]
  simp only [bracket,trPair_sub]
  ring

theorem bochner (h : MetricGerm H z) (hh : tension H =ᶠ[𝓝 z] 0) :
    (Weak.lap (Hermitian.density H) z : ℂ) =
      trPair (cov H hol (speed H hol) z) (cov H (bar hol) (speed H (bar hol)) z) +
        ric H (bar hol) hol z / 4 := by
  have he : cx (Hermitian.density H) =ᶠ[𝓝 z] area H hol := by
    filter_upwards [h.near] with y hy
    have h₁ := dual_speed hy hol
    have h₂ : star (area H hol y) = area H hol y :=
      (h₁.pair (h₁.symm hy.positive.self_of_nhds.isHermitian) hy.unit).symm
    change (Hermitian.density H y : ℂ) = _
    rw [← area_eq_density hy,Complex.conj_eq_iff_re.mp h₂]
  have hw : W hol (area H hol) =ᶠ[𝓝 z] current (cov H hol (speed H hol)) (speed H (bar hol)) := by
    filter_upwards [h.near,hh] with y hy ht
    rw [area,W_speed_current hy,show cov H (bar hol) (speed H hol) y = 0 from ht,trPair_zero,add_zero]
    rfl
  have hz : cov H hol (cov H (bar hol) (speed H hol)) z = 0 := by
    change cov H hol (tension H) z = 0
    rw [cov_apply,W_congr hol hh,show (0 : ℂ → Mat r) = fun _ => 0 from rfl,W_const,hh.eq_of_nhds]
    simp
  rw [← mixed_cx h.hermitianDensity,mixed_congr he,mixed,W_congr _ hw,
    W_current H _ (h.cov _ (h.speed _)) (h.speed _),curvature h _ _ (h.speed _),hz]
  rw [trPair_comm (0 - _),trPair_sub,trPair_zero,trPair_smul,trPair_comm (speed H (bar hol) z),comm_pair]
  simp only [ric,bar_bar]
  ring

theorem lap_density_nonneg (h : MetricGerm H z) (hh : tension H =ᶠ[𝓝 z] 0) :
    0 ≤ Weak.lap (Hermitian.density H) z := by
  have he := congrArg Complex.re (bochner h hh)
  simp only [Complex.ofReal_re,Complex.add_re,Complex.div_ofNat_re] at he
  rw [he]
  exact add_nonneg ((dual_cov_speed h hol hol).pos h.positive.self_of_nhds)
    (div_nonneg (ric_nonneg h) (by norm_num))

end
end ZilberPink.Energy.Dirichlet
