import ZilberPink.DirichletJacobi
import ZilberPink.DirichletAdjoint

/-!
# First and second derivatives of the deformed density

At a harmonic section the first derivative is the Hopf
pairing plus a divergence. The mixed derivative is twice
a square, the curvature term, and a divergence.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H : E → Mat r} {μ : E → ℂ} {u v : E × E}

def hopf (H : E → Mat r) (v : E × E) := current (speed H v) (speed H v)

def density (H : E → Mat r) (μ : E → ℂ) (v : E × E) :=
  deformed μ (area H v) (hopf H v) (hopf H (bar v))

def shear (H : E → Mat r) (μ : E → ℂ) (u v : E × E) (x : E) :=
  cov H (bar v) (speed H u) x - W u μ x • speed H v x

def shearBar (H : E → Mat r) (μ : E → ℂ) (u v : E × E) (x : E) :=
  cov H v (speed H (bar u)) x - star (W u μ x) • speed H (bar v) x

variable (h : MetricGerm H x) (k : Centered μ x u) (hz : cov H (bar v) (speed H v) x = 0)

include h in
theorem MetricGerm.area (v : E × E) : Smooth (area H v) x := (h.speed _).current (h.speed _)

include h in
theorem MetricGerm.hopf (v : E × E) : Smooth (hopf H v) x := (h.speed _).current (h.speed _)

include h k in
theorem MetricGerm.density (v : E × E) : Smooth (density H μ v) x :=
  k.smooth_deformed (h.area v) (h.hopf v) (h.hopf (bar v))

include h in
theorem dual_shear : Dual (H x) (shear H μ u v x) (shearBar H μ u v x) := by
  have hd := dual_cov_speed h (bar v) u
  rw [bar_bar] at hd
  exact hd.sub ((dual_speed h v).scale (W u μ x))

include h in
theorem ric_nonneg : 0 ≤ (ric H u v x).re :=
  ((dual_speed h u).bracket (dual_speed h v)).pos h.positive.self_of_nhds

include h k hz in
theorem W_density :
    W u (density H μ v) x = W v (fluxA H u v) x + W (bar v) (fluxB H u v) x -
      W u μ x * hopf H v x := by
  rw [density,W_deformed k (h.area _) (h.hopf _) (h.hopf _),W_area h u v hz]

include h k hz in
theorem W_density_shear :
    W u (density H μ v) x = W v (fluxA H u v) x + trPair (speed H v x) (shear H μ u v x) := by
  rw [W_density h k hz,W_fluxB h u v hz,shear,trPair_sub,trPair_smul,hopf,current]
  ring

theorem trPair_diff (A B C D : Mat r) (a b : ℂ) :
    trPair (A - a • B) (C - b • D) =
      trPair A C - a * trPair B C - b * trPair A D + a*b*trPair B D := by
  simp only [trPair,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,trace_smul,trace_sub,smul_eq_mul]
  ring

include h k hz in
theorem mixed_density :
    mixed u (density H μ v) x = 2 * trPair (shearBar H μ u v x) (shear H μ u v x) + ric H u v x / 2 +
      2 * W (bar v) (fluxC H u v) x + W v (W (bar u) (fluxA H u v)) x -
      W (bar v) (W (bar u) (fluxB H u v)) x := by
  rw [density,mixed_deformed k (h.area _) (h.hopf _) (h.hopf _),mixed_area h u v hz,
    shearBar,shear,trPair_diff]
  simp only [hopf,W_speed_sq h,area,current]
  rw [trPair_comm (cov H v (speed H (bar u)) x) (speed H v x),
    trPair_comm (speed H (bar v) x) (speed H v x)]
  ring

end
end ZilberPink.Energy.Dirichlet
