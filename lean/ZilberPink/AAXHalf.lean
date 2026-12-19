import ZilberPink.AAXSquare

/-!
# Uniform extraction of square roots for line detectors
-/

namespace ZilberPink.Coordinates.Tensor

open Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ}

private theorem near_format (m k : ℕ) :
    ∀ᶠ X in 𝓝 (0 : Mat r), ∀ (G : Set (Mat r)) (D : LineDetector G),
      (D.m,D.k) = (m,k) → exp (X+X) ∈ G → exp X ∈ G := by
  have hρ : Continuous (rho (r := r) m k) := by
    refine continuous_pi fun i => continuous_pi fun j => continuousOn_univ.mp ?_
    exact rho_continuousOn m k (fun u t => ((continuous_apply t).comp (continuous_apply u)).continuousOn) i j
  have h : Tendsto (fun X : Mat r => rho m k (exp X)) (𝓝 0) (𝓝 1) := by
    simpa only [Function.comp_apply,exp_zero,rho_one] using
      (hρ.continuousAt.comp (show AnalyticAt ℂ exp (0 : Mat r) from exp_analytic _).continuousAt).tendsto
  filter_upwards [h.eventually eventually_square_line] with X h G D he hG
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨_,c,hc,hv⟩ := (D.detects _).mp hG
  rw [Matrix.exp_add_of_commute _ _ (Commute.refl X),rho_mul] at hv
  exact (D.detects _).mpr ⟨((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X)).ne_zero,
    h D.v c D.ne hc hv⟩

theorem eventually_halve (F : Finset (ℕ × ℕ)) :
    ∀ᶠ X in 𝓝 (0 : Mat r), ∀ (G : Set (Mat r)) (D : LineDetector G),
      (D.m,D.k) ∈ F → exp (X+X) ∈ G → exp X ∈ G := by
  filter_upwards [eventually_all.mpr (fun t : F => near_format (r := r) t.val.1 t.val.2)]
    with X h G D hD
  exact h ⟨_,hD⟩ G D rfl

end
end ZilberPink.Coordinates.Tensor
