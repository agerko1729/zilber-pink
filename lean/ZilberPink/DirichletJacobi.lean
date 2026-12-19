import ZilberPink.DirichletBeltrami
import ZilberPink.DirichletTrace

/-!
# The mixed derivative before integration

Differentiate the energy directly. Stationarity at the center
makes the acceleration term a spatial divergence. There is
no need to differentiate a family of stationarity equations.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H : E → Mat r}

def fluxA (H : E → Mat r) (u v : E × E) := current (speed H u) (speed H (bar v))

def fluxB (H : E → Mat r) (u v : E × E) := current (speed H v) (speed H u)

def fluxC (H : E → Mat r) (u v : E × E) := current (speed H v) (cov H (bar u) (speed H u))

def area (H : E → Mat r) (v : E × E) := current (speed H v) (speed H (bar v))

def ric (H : E → Mat r) (u v : E × E) (x : E) : ℂ :=
  trPair (bracket (speed H u x) (speed H v x)) (bracket (speed H (bar v) x) (speed H (bar u) x))

variable (h : MetricGerm H x) (u v : E × E)

include h in
theorem MetricGerm.fluxA : Smooth (fluxA H u v) x := (h.speed _).current (h.speed _)

include h in
theorem MetricGerm.fluxB : Smooth (fluxB H u v) x := (h.speed _).current (h.speed _)

include h in
theorem MetricGerm.fluxC : Smooth (fluxC H u v) x := (h.speed _).current (h.cov _ (h.speed _))

include h in
theorem W_fluxB (hz : cov H (bar v) (speed H v) x = 0) :
    W (bar v) (fluxB H u v) x = trPair (speed H v x) (cov H (bar v) (speed H u) x) := by
  rw [fluxB,W_current H (bar v) (h.speed v) (h.speed u),hz,zero_trPair,zero_add]

include h in
theorem W_area (hz : cov H (bar v) (speed H v) x = 0) :
    W u (area H v) x = W v (fluxA H u v) x + W (bar v) (fluxB H u v) x := by
  rw [area,W_speed_current_expand h,← W_fluxB h u v hz,fluxB,fluxA]
  ring

private theorem curvature_pair (A B C D : Mat r) :
    trPair B (bracket (bracket C D) A) = -trPair (bracket A B) (bracket D C) := by
  rw [trPair_comm,trPair_bracket,trPair_comm (bracket C D)]
  simp only [bracket,trPair_sub]
  ring

include h in
theorem mixed_area (hz : cov H (bar v) (speed H v) x = 0) :
    mixed u (area H v) x =
      2 * trPair (cov H v (speed H (bar u)) x) (cov H (bar v) (speed H u) x) + ric H u v x / 2 +
      2 * W (bar v) (fluxC H u v) x + W v (W (bar u) (fluxA H u v)) x -
      W (bar v) (W (bar u) (fluxB H u v)) x := by
  let F := current (speed H v) (cov H (bar v) (speed H u))
  have hf : Smooth F x := (h.speed v).current (h.cov _ (h.speed u))
  have he : W u (area H v) =ᶠ[𝓝 x] (2:ℂ) • F + W v (fluxA H u v) - W (bar v) (fluxB H u v) :=
    h.near.mono fun _ hy => W_speed_current_expand hy u v (bar v)
  have ha := h.fluxA u v
  have hb := h.fluxB u v
  rw [mixed,W_congr _ he,W_sub _ ((hf.scale _).add (ha.W _)) (hb.W _),
    W_add _ (hf.scale _) (ha.W _),W_scale _ _ hf,W_comm (bar u) v ha,W_comm (bar u) (bar v) hb]
  have hd : W (bar v) (fluxC H u v) x =
      trPair (speed H v x) (cov H (bar v) (cov H (bar u) (speed H u)) x) := by
    rw [fluxC,W_current H (bar v) (h.speed v) (h.cov _ (h.speed u)),hz,zero_trPair,zero_add]
  rw [hd,show F = current _ _ from rfl,W_current H (bar u) (h.speed v) (h.cov _ (h.speed u)),
    torsion h (bar u) v,curvature h (bar u) (bar v) (h.speed u),trPair_sub,trPair_smul,curvature_pair,
    smul_eq_mul,ric]
  ring

end
end ZilberPink.Energy.Dirichlet
