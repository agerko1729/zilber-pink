import ZilberPink.BoundaryFamilySlope
import ZilberPink.BoundaryFamilyShear
import ZilberPink.BoundaryFamilyLocal

/-! Analytic shearing after ramification. The vanishing order of
the comparison error exceeds the differences of the cyclic weights. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {T : Mat r}
  (D : Residue.Data T) {C : ℂ × E → Mat r}

theorem cyclic_comparison (h : AnalyticAt ℂ C (0,s)) (hd : (C (0,s)).det ≠ 0) (δ : ℂ) :
    ∃ A : ℂ × E → Mat r, AnalyticAt ℂ A (0,s) ∧ (∀ y, A (0,y) = D.P δ * C (0,y)) ∧
      ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → A t =
        (D.P t.1)⁻¹ * C (powerMap D.m t) * (C (0,t.2))⁻¹ * D.P (δ*t.1) * C (0,t.2) := by
  obtain ⟨G,ha,he⟩ := matrix_slope h
  let B := fun t : ℂ × E => C (0,t.2)
  let A := fun t => (D.P δ + erase (pieces D) t.1 * G (powerMap D.m t) * (B t)⁻¹ * D.P (δ*t.1)) * B t
  have hb : AnalyticAt ℂ B (0,s) := h.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl
  have hi : AnalyticAt ℂ (fun t => (B t)⁻¹) (0,s) := (analytic_inv_frame_at hd).comp_of_eq hb rfl
  have hg : AnalyticAt ℂ (fun t => G (powerMap D.m t)) (0,s) := by
    exact ha.comp_of_eq ((analyticAt_fst.pow D.m).prod analyticAt_snd) (by change ((0:ℂ)^D.m,s) = (0,s); rw [zero_pow D.pos.ne'])
  have hp : AnalyticAt ℂ (fun t : ℂ × E => D.P (δ*t.1)) (0,s) :=
    (analytic_P D _).comp (analyticAt_const.fun_mul analyticAt_fst)
  have hz : AnalyticAt ℂ (fun t : ℂ × E => erase (pieces D) t.1) (0,s) :=
    (analytic_erase _ _).comp analyticAt_fst
  have hf : AnalyticAt ℂ A (0,s) := Relative.analytic_mul (analyticAt_const.add
    (Relative.analytic_mul (Relative.analytic_mul (Relative.analytic_mul hz hg) hi) hp)) hb
  refine ⟨A,hf,fun y => by simp [A,B,erase_zero],?_⟩
  filter_upwards [(powerMap_limit D.pos).eventually he,
    (continuous_id.matrix_det.continuousAt.comp hb.continuousAt).eventually_ne hd] with t he hb hn
  change (B t).det ≠ 0 at hb
  have he' : C (powerMap D.m t) = B t + t.1^D.m • G (powerMap D.m t) := he
  have hh : (D.P t.1)⁻¹ * D.P (δ*t.1) = D.P δ := by
    rw [mul_comm,P_mul,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.P_det hn))]
  change A t = (D.P t.1)⁻¹ * C (powerMap D.m t) * (B t)⁻¹ * D.P (δ*t.1) * B t
  rw [he',mul_add,add_mul,add_mul,mul_assoc (D.P t.1)⁻¹ (B t),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),mul_one,hh,mul_smul_comm,←smul_mul_assoc,←erase_eq D hn]

theorem cyclic_factor {A U V : Mat r} {L : Fin D.m → Mat r} {z δ : ℂ} (hd : U.det ≠ 0)
    (he : ∀ i, U * L i = pieces D i * U)
    (ha : A = (D.P z)⁻¹ * V * U⁻¹ * D.P (δ*z) * U) :
    A * erase L (δ*z) = (δ*z)^D.m • ((D.P z)⁻¹ * V) := by
  rw [ha,mul_assoc,intertwines_erase he,mul_assoc,←mul_assoc (D.P _),P_erase,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]

theorem step_scalar {a : Fin r → ℤ} {B : Mat r} {c : ℂ} (hc : c ≠ 0) (p : ℤ) :
    step a (c • B) p = step a B p := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [smul_mulVec]
    exact (stepSpace a B p).smul_mem c ⟨u,hu,rfl⟩
  rintro ⟨u,hu,rfl⟩
  refine ⟨c⁻¹ • u,fun i hi => by simp [hu i hi],?_⟩
  rw [smul_mulVec,mulVec_smul,smul_inv_smul₀ hc]

end
end ZilberPink.Fuchsian.BoundaryFamily
