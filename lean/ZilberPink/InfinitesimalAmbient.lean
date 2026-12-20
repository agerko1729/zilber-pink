import ZilberPink.InfinitesimalVelocity

/-!
# The universal analytic system in all split coefficients
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

abbrev Space (d : Fin r → ℤ) (l : ℕ) := Slots d l → ℂ

def system (d : Fin r → ℤ) (l : ℕ) (p : Space d l × ℂ) :=
  ((scalarPart p.1).eval p.2)⁻¹ • evaluate (matrixPart p.1) p.2

def frameLinear (d : Fin r → ℤ) (l : ℕ) : Space d l →L[ℂ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := framePart, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

variable {w : Space d l}

theorem analytic_frame (w : Space d l) : AnalyticAt ℂ framePart w :=
  (frameLinear d l).analyticAt _

theorem derivative_frame (w v : Space d l) : fderiv ℂ framePart w v = framePart v := by
  exact congrArg (fun g : Space d l →L[ℂ] Mat r => g v) (frameLinear d l).hasFDerivAt.fderiv

theorem analytic_poly {n : ℕ} (b : Fin n → Slots d l) (p : Space d l × ℂ) :
    AnalyticAt ℂ (fun z : Space d l × ℂ => (Family.poly (z.1 ∘ b)).eval z.2) p := by
  simp_rw [Family.poly_value]
  apply Finset.analyticAt_fun_sum
  intro i _
  let g : Space d l →L[ℂ] ℂ := ContinuousLinearMap.proj (b i)
  exact ((g.analyticAt _).comp analyticAt_fst).mul (analyticAt_snd.pow _)

theorem analytic_matrix (p : Space d l × ℂ) : AnalyticAt ℂ (fun z => evaluate (matrixPart z.1) z.2) p := by
  let H : Space d l × ℂ → Mat r := fun z => evaluate (matrixPart z.1) z.2
  have he : H = fun z => ∑ i, ∑ j, H z i j • (Matrix.single i j 1 : Mat r) := by
    funext t
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  change AnalyticAt ℂ H p
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  have ht : AnalyticAt ℂ (fun z => H z i j) p := analytic_poly (fun k => .inr (.inl ⟨i,j,k⟩)) p
  exact ht.smul analyticAt_const

theorem analytic_system (h : scalarPart w = polePolynomial P) {x : ℂ} (hx : x ∉ P) :
    AnalyticAt ℂ (system d l) (w,x) := by
  have ht : AnalyticAt ℂ (fun z : Space d l × ℂ => (scalarPart z.1).eval z.2) (w,x) :=
    analytic_poly Sum.inl _
  have hn : (scalarPart w).eval x ≠ 0 := by rw [h,eval_polePolynomial];exact (poles_ne_zero P x).mpr hx
  exact (ht.inv hn).fun_smul (analytic_matrix _)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
