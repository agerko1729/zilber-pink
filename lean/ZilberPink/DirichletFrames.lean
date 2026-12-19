import ZilberPink.DirichletDensity

/-!
# Constant changes of local flat frame

Both the density and the three scalar fields appearing
in its divergence terms agree on overlaps.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H J : E → Mat r} {A B : Mat r}

def change (A B : Mat r) (F : E → Mat r) := (fun _ => A) * F * (fun _ => B)

theorem W_change (h : Smooth H x) (v : E × E) :
    W v (change A B H) x = A * W v H x * B := by
  rw [change,W_mul v ((Smooth.const A).mul h) (Smooth.const B),W_mul v (Smooth.const A) h]
  simp only [W_const,zero_mul,zero_add,mul_zero,add_zero]

theorem speed_change (h : Smooth H x) (ha : IsUnit A.det) (he : J =ᶠ[𝓝 x] change A B H)
    (v : E × E) : speed J v x = B⁻¹ * speed H v x * B := by
  change (J x)⁻¹ * W v J x = B⁻¹ * ((H x)⁻¹ * W v H x) * B
  rw [W_congr _ he,W_change h,he.eq_of_nhds]
  change (A * H x * B)⁻¹ * (A * W v H x * B) = _
  simp only [Matrix.mul_inv_rev,mul_assoc,← mul_assoc A⁻¹ A,nonsing_inv_mul _ ha,one_mul]

theorem cov_change (h : MetricGerm H x) (ha : IsUnit A.det) (hb : IsUnit B.det)
    (he : J =ᶠ[𝓝 x] change A B H) (v w : E × E) :
    cov J v (speed J w) x = B⁻¹ * cov H v (speed H w) x * B := by
  have hw : speed J w =ᶠ[𝓝 x] change B⁻¹ B (speed H w) := by
    filter_upwards [h.near,eventually_eventually_nhds.mpr he] with y hy hh
    exact speed_change hy.smooth ha hh w
  rw [cov_apply,cov_apply,W_congr _ hw,W_change (h.speed w),
    speed_change h.smooth ha he v,speed_change h.smooth ha he w]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_assoc,
    ← mul_assoc B B⁻¹,mul_nonsing_inv _ hb,one_mul]

theorem trPair_change (hb : IsUnit B.det) (C D : Mat r) :
    trPair (B⁻¹ * C * B) (B⁻¹ * D * B) = trPair C D := by
  simp only [trPair,mul_assoc,← mul_assoc B B⁻¹,mul_nonsing_inv _ hb,one_mul]
  rw [trace_mul_comm B⁻¹,mul_assoc,mul_assoc,mul_nonsing_inv _ hb,mul_one]

structure Fields where
  value : ℂ
  A : ℂ
  B : ℂ
  C : ℂ

def fields (H : E → Mat r) (μ : E → ℂ) (u v : E × E) (x : E) : Fields :=
  ⟨density H μ v x,fluxA H u v x,fluxB H u v x,fluxC H u v x⟩

theorem fields_change (h : MetricGerm H x) (ha : IsUnit A.det) (hb : IsUnit B.det)
    (he : J =ᶠ[𝓝 x] change A B H) (μ : E → ℂ) (u v : E × E) :
    fields J μ u v x = fields H μ u v x := by
  simp only [fields,density,deformed,fluxA,fluxB,fluxC,area,hopf,current,
    Pi.mul_apply,Pi.add_apply,Pi.sub_apply,cov_change h ha hb he,speed_change h.smooth ha he,trPair_change hb]

end
end ZilberPink.Energy.Dirichlet
