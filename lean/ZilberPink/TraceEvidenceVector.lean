import ZilberPink.TraceEvidenceBranch

/-!
# Arithmetic velocities in affine coordinates
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

variable {d : ℕ} {g : ℂ → Vec d} {t : ℂ}

def speed (δ : ArithmeticDerivation) (g : ℂ → Vec d) (t : ℂ) : Vec d :=
  (δ ∘ g t) - δ t • deriv g t

theorem speed_deriv (δ : ArithmeticDerivation) (h : ∀ i, AlgebraicGerm (fun u => g u i) t) :
    HasDerivAt (speed δ g) (speed δ (deriv g) t) t := by
  have hf := analyticAt_pi_iff.mpr (fun i => (h i).1)
  apply hasDerivAt_pi.mpr
  intro i
  have hk : deriv (fun z => g z i) =ᶠ[𝓝 t] (fun z => deriv g z i) :=
    hf.eventually_analyticAt.mono fun _ h' => (hasDerivAt_pi.mp h'.differentiableAt.hasDerivAt i).deriv
  have hv := (h i).drift δ 2
  have he : (fun z => speed δ g z i) =ᶠ[𝓝 t] raw δ (fun z => g z i) :=
    hk.mono fun z hz => by simp only [raw,hz,speed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  apply (hv.right.differentiableAt.hasDerivAt.congr_of_eventuallyEq he).congr_deriv
  have hh := hv.derivative.value
  rw [hk.self_of_nhds,hk.deriv_eq,(hasDerivAt_pi.mp hf.deriv.differentiableAt.hasDerivAt i).deriv] at hh
  exact eq_sub_of_add_eq hh.symm

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
