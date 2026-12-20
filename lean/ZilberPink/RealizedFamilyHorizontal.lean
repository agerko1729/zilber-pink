import ZilberPink.RealizedFamilyFlags
import ZilberPink.FlatFormTransverse

/-!
# Griffiths transversality on all plots of the punctured-line model
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

variable {n : ℕ} {f : Vec n → Space P}

theorem analytic_coord (h : (model P).Plot f) : AnalyticAt ℂ (coord ∘ f) 0 := by
  have ha := analyticAt_pi_iff.mp (h.analytic_chart (j := 0) (by simp)) 1
  simpa [Function.comp_def] using ha

theorem compose_tangent {g : Vec n → ℂ} {B : ℂ → Mat r} {D : Mat r}
    (hB : HasDerivAt B D (g 0)) (hg : AnalyticAt ℂ g 0) (v : Vec n) :
    tangent (B ∘ g) v = fderiv ℂ g 0 v • D := by
  ext i j
  let T := (ContinuousLinearMap.proj i).comp (FlatForm.col j)
  have h := (T.hasFDerivAt.comp 0 (hB.hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt)).fderiv
  exact DFunLike.congr_fun h v

namespace PositiveSystem

variable (H : PositiveSystem A B x L Γ w a Q) {i y : Space P}

theorem derivative (h : y ∈ H.patch i) :
    HasDerivAt (H.initials i) ((H.frame i (coord y))⁻¹ * (deriv B (coord y) - A (coord y) * B (coord y))) (coord y) := by
  have hm : LinearAt A (H.frame i) (coord y) := (H.localFrame i).solves _ h
  have ht := (H.flag _ (coord_notMem y)).differentiableAt.hasDerivAt
  apply ((inverse_derivative hm (H.det i h)).fun_mul ht).congr_deriv
  simp only [neg_mul,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det i h)),mul_sub]
  abel

theorem transverse (hf : (model P).Plot f) (hi : ∀ᶠ t in 𝓝 0, f t ∈ H.patch i) :
    HorizontalFrame a (H.hodge i ∘ f) (H.initials i ∘ coord ∘ f) := by
  let z := coord (f 0)
  have h := hi.self_of_nhds
  have hg := analytic_coord hf
  have hB : AnalyticAt ℂ (H.initials i) z :=
    (LogDegree.analytic_inverse ((H.localFrame i).analytic h) (H.det i h)).fun_mul (H.flag _ (coord_notMem _))
  have hh : AnalyticAt ℂ (H.initials i ∘ coord ∘ f) 0 := hB.comp hg
  refine ⟨fun k j => ?_,hi.mono (fun t ht => ⟨(H.flags i ht).1,(H.hodge_spec ht).2⟩),?_⟩
  · exact analyticAt_pi_iff.mp (((FlatForm.col j).analyticAt _).comp hh) k
  intro v j
  have he := compose_tangent (g := coord ∘ f) (H.derivative h) hg v
  apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (H.flags i h).1) _ _).mpr
  intro k hk
  change ((H.initials i z)⁻¹ * tangent (H.initials i ∘ coord ∘ f) v) k j = 0
  rw [he,initials,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (H.det i h)),
    mul_smul_comm,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det i h)),
    Matrix.smul_apply,H.drop _ (coord_notMem (f 0)) k j (lt_of_not_ge hk),smul_zero]

end PositiveSystem

end RealizedFamily
end
end ZilberPink.Fuchsian
