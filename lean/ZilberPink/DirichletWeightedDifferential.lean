import ZilberPink.DirichletSign

/-!
# Variation without stationarity

The extra term in the first derivative pairs spatial tension
with parameter velocity. In the second derivative spatial
tension is paired with parameter tension.
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H : E → Mat r} {μ : E → ℂ} {u v : E × E}

def tau (H : E → Mat r) (v : E × E) := cov H (bar v) (speed H v)

theorem dual_tau (h : MetricGerm H x) (v : E × E) : Dual (H x) (tau H v x) (tau H v x) := by
  have ht := dual_cov_speed h (bar v) v
  rwa [bar_bar,torsion h v (bar v)] at ht

variable (h : MetricGerm H x) (k : Centered μ x u)

include h k in
theorem first :
    W u (density H μ v) x = W v (fluxA H u v) x + trPair (speed H v x) (shear H μ u v x) -
      trPair (tau H v x) (speed H u x) := by
  rw [density,W_deformed k (h.area _) (h.hopf _) (h.hopf _),area,W_speed_current_expand h,
    W_current H (bar v) (h.speed v) (h.speed u),shear,trPair_sub,trPair_smul,hopf,current,fluxA,tau]
  ring

private theorem curvature_pair (A B C D : Mat r) :
    trPair B (bracket (bracket C D) A) = -trPair (bracket A B) (bracket D C) := by
  rw [trPair_comm,trPair_bracket,trPair_comm (bracket C D)]
  simp only [bracket,trPair_sub]
  ring

include h in
theorem mixed_area :
    mixed u (area H v) x =
      2 * trPair (cov H v (speed H (bar u)) x) (cov H (bar v) (speed H u) x) + ric H u v x / 2 +
      2 * W (bar v) (fluxC H u v) x + W v (W (bar u) (fluxA H u v)) x -
      W (bar v) (W (bar u) (fluxB H u v)) x - 2 * trPair (tau H v x) (tau H u x) := by
  let F := current (speed H v) (cov H (bar v) (speed H u))
  have hf : Smooth F x := (h.speed v).current (h.cov _ (h.speed u))
  have he : W u (area H v) =ᶠ[𝓝 x] (2:ℂ) • F + W v (fluxA H u v) - W (bar v) (fluxB H u v) :=
    h.near.mono fun _ hy => W_speed_current_expand hy u v (bar v)
  have ha := h.fluxA u v
  have hb := h.fluxB u v
  rw [mixed,W_congr _ he,W_sub _ ((hf.scale _).add (ha.W _)) (hb.W _),
    W_add _ (hf.scale _) (ha.W _),W_scale _ _ hf,W_comm (bar u) v ha,W_comm (bar u) (bar v) hb]
  have hd : W (bar v) (fluxC H u v) x = trPair (tau H v x) (tau H u x) +
      trPair (speed H v x) (cov H (bar v) (cov H (bar u) (speed H u)) x) := by
    rw [fluxC,W_current H (bar v) (h.speed v) (h.cov _ (h.speed u))]
    rfl
  rw [hd,show F = current _ _ from rfl,W_current H (bar u) (h.speed v) (h.cov _ (h.speed u)),
    torsion h (bar u) v,curvature h (bar u) (bar v) (h.speed u),trPair_sub,trPair_smul,curvature_pair,
    smul_eq_mul,ric]
  ring

include h k in
theorem second :
    mixed u (density H μ v) x = 2 * trPair (shearBar H μ u v x) (shear H μ u v x) + ric H u v x / 2 +
      2 * W (bar v) (fluxC H u v) x + W v (W (bar u) (fluxA H u v)) x -
      W (bar v) (W (bar u) (fluxB H u v)) x - 2 * trPair (tau H v x) (tau H u x) := by
  rw [density,mixed_deformed k (h.area _) (h.hopf _) (h.hopf _),mixed_area h,
    shearBar,shear,trPair_diff]
  simp only [hopf,W_speed_sq h,area,current]
  rw [trPair_comm (cov H v (speed H (bar u)) x) (speed H v x),
    trPair_comm (speed H (bar v) x) (speed H v x)]
  ring

end
end ZilberPink.Energy.Dirichlet.Weighted
