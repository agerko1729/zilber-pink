import ZilberPink.DirichletTension
import ZilberPink.ACBDisk

/-!
# Differentiating the action on a moving eigensection

The two directions are twice the Wirtinger derivatives.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix Filter Set Function Energy.Dirichlet PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : ℂ → Mat r} {x : ℂ}

private def act : Mat r →L[ℝ] (Vec r →L[ℝ] Vec r) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => LinearMap.toContinuousLinearMap (A.mulVecLin.restrictScalars ℝ)
    map_add' := by intro A B; apply ContinuousLinearMap.ext; exact Matrix.add_mulVec A B
    map_smul' := by intro c A; apply ContinuousLinearMap.ext; exact Matrix.smul_mulVec c A }

theorem W_eigen {f : ℂ → Vec r} (hB : Smooth B x) (hf : Smooth f x) (t : ℂ × ℂ)
    {c : ℂ} (he : ∀ᶠ z in 𝓝 x, (B z).mulVec (f z) = c • f z) :
    (W t B x).mulVec (f x) = c • W t f x - (B x).mulVec (W t f x) := by
  let F := fun z => (B z).mulVec (f z)
  have hg (v : ℂ) : D v F x = (D v B x).mulVec (f x) + (B x).mulVec (D v f x) := by
    have h := (act.hasFDerivAt.comp x hB.diff.hasFDerivAt).clm_apply hf.diff.hasFDerivAt
    rw [add_comm]
    exact DFunLike.congr_fun h.fderiv v
  have h : W t F x = c • W t f x := (W_congr t (show F =ᶠ[𝓝 x] c • f from he)).trans (W_scale t c hf)
  rw [eq_sub_iff_add_eq,← h]
  simp only [W,Pi.add_apply,Pi.smul_apply,add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,hg,smul_add]
  abel

theorem W_holomorphic {f : ℂ → Vec r} (hf : DifferentiableAt ℂ f x) :
    W hol f x = (2:ℂ) • deriv f x ∧ W (bar hol) f x = 0 := by
  have he (v : ℂ) : D v f x = v • deriv f x :=
    DFunLike.congr_fun (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv v
  simp [W,hol,bar,he,smul_smul,Complex.I_mul_I,two_smul]

def conjugateVector (r : ℕ) : Vec r →L[ℝ] Vec r :=
  LinearMap.toContinuousLinearMap {
    toFun := star
    map_add' := star_add
    map_smul' := by intro c u; simp }

theorem W_antiholomorphic {f : ℂ → Vec r} (hf : AnalyticAt ℂ f x) :
    Smooth (star ∘ f) x ∧ W hol (star ∘ f) x = 0 := by
  have hs : Smooth f x := hf.eventually_analyticAt.mono fun _ h => h.restrictScalars.contDiffAt
  refine ⟨hs.clm (conjugateVector r),?_⟩
  have he := W_anti (conjugateVector r) (fun y => by
    change star (Complex.I • y) = -(Complex.I • star y)
    simp) (bar hol) hs (g := star ∘ f) (Eventually.of_forall fun _ => rfl)
  rw [bar_bar,(W_holomorphic hf.differentiableAt).2,map_zero] at he
  exact he.symm

end
end ZilberPink.Coordinates.WeilHarmonic
