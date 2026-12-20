import ZilberPink.TraceEvidenceForm
import ZilberPink.TraceEvidenceVector

/-!
# Pullback of a flat arithmetic form along a complex algebraic germ
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Form

variable {d : ℕ} (D : Form d r) (δ : ArithmeticDerivation) {g : ℂ → Vec d} {t : ℂ}

def equation (g : ℂ → Vec d) (t : ℂ) := D.C (g t) (deriv g t)

def correction (g : ℂ → Vec d) (t : ℂ) := D.C (g t) (speed δ g t)

private theorem chain_form {q : ℂ → Vec d} {v : Vec d} (hw : g t ∈ D.locus)
    (hg : DifferentiableAt ℂ g t) (hq : HasDerivAt q v t) :
    HasDerivAt (fun u => D.C (g u) (q u))
      (fderiv ℂ D.C (g t) (deriv g t) (q t) + D.C (g t) v) t := by
  letI : NormedAddCommGroup (Vec d →L[ℂ] Mat r) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℂ (Vec d →L[ℂ] Mat r) := ContinuousLinearMap.toNormedSpace
  have h : HasDerivAt (D.C ∘ g) (fderiv ℂ D.C (g t) (deriv g t)) t := by
    exact (D.diff _ hw).hasFDerivAt.comp_hasDerivAt_of_eq (l:=D.C) t hg.hasDerivAt rfl
  exact h.clm_apply hq

theorem differential (hw : g t ∈ D.locus) (hg : AnalyticAt ℂ g t) :
    HasDerivAt (D.equation g)
      (fderiv ℂ D.C (g t) (deriv g t) (deriv g t) + D.C (g t) (deriv (deriv g) t)) t :=
  D.chain_form hw hg.differentiableAt hg.deriv.differentiableAt.hasDerivAt

theorem velocity (hw : g t ∈ D.locus) (hg : AnalyticAt ℂ g t) :
    arithVel δ (D.equation g) t =
      fderiv ℂ D.C (g t) (speed δ g t) (deriv g t) + D.C (g t) (speed δ (deriv g) t) := by
  change δ.mat (D.C (g t) (deriv g t)) - δ t • deriv (D.equation g) t = _
  erw [D.arithmetic_derivative δ hw,(D.differential hw hg).deriv]
  simp only [speed,map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_add]
  abel

theorem solves (hw : ∀ᶠ u in 𝓝 t, g u ∈ D.locus) (hg : ∀ i, AlgebraicGerm (fun u => g u i) t) :
    SolvesAt (D.equation g) (arithVel δ (D.equation g)) (D.correction δ g) t := by
  have ha := analyticAt_pi_iff.mpr (fun i => (hg i).1)
  have he := hw.self_of_nhds
  have hu := tangent_deriv ha.differentiableAt hw
  have hv : speed δ g t ∈ tangent D.locus (g t) :=
    (tangent D.locus (g t)).sub_mem (tangent_delta δ he) ((tangent D.locus (g t)).smul_mem _ hu)
  have hf := D.flat _ he _ hu _ hv
  have hd := D.chain_form he ha.differentiableAt (speed_deriv δ hg)
  apply hd.congr_deriv
  rw [D.velocity δ he ha,sub_eq_iff_eq_add.mp hf]
  exact add_assoc _ _ _

end Form
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
