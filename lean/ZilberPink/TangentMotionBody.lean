import ZilberPink.TangentMotionKernel

/-!
# The unframed velocity is independent of the chosen frame lift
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ConstantRank GaugeFamily
variable {k : ℕ} (D : Specialization.Chart (source C 0) k)

def forgetFrame (d : Fin r → ℤ) (l : ℕ) : Space d l →L[ℂ] Space d l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => setMark w 0
      map_add' := by
        intro w v;funext i
        rcases i with j | k | ⟨a,b⟩
        · rfl
        · rfl
        exact (zero_add _).symm
      map_smul' := by
        intro c w;funext i
        rcases i with j | k | ⟨a,b⟩
        · rfl
        · rfl
        exact (mul_zero _).symm }

theorem basis_at (W : Slots d l → Ring h) (y : Vec h) : AnalyticAt ℂ (basis W) y := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (W i)

theorem velocity_eq_of_source (W : Slots d l → Ring h) {a : Vec n} {b : Vec k}
    (he : fderiv ℂ (source C) 0 a = fderiv ℂ D.g 0 b) :
    let w := active C (basis W) 0
    let v := basis W (source C 0)
    velocity (scalarPart w) (matrixPart w) (fderiv ℂ (active C (basis W)) 0 a) =
      velocity (scalarPart v) (matrixPart v) (fderiv ℂ (basis W ∘ D.g) 0 b) := by
  let T := forgetFrame d l
  let g := active C (basis W)
  let f := basis W
  have hT : T ∘ g = T ∘ (f ∘ source C) := by
    funext t i
    rcases i with j | k | ⟨a,b⟩ <;> rfl
  have hc : AnalyticAt ℂ (source C) 0 := (analytic_base h r _).comp C.analytic
  have hg : DifferentiableAt ℂ g 0 := (active_analytic C W).differentiableAt
  have hf : DifferentiableAt ℂ f (source C 0) := (basis_at W (source C 0)).differentiableAt
  have hv : fderiv ℂ (T ∘ g) 0 a = fderiv ℂ (T ∘ (f ∘ source C)) 0 a := congrArg (fun u : Vec n → Space d l => fderiv ℂ u 0 a) hT
  rw [fderiv_comp _ T.differentiableAt hg,T.fderiv,
    fderiv_comp _ T.differentiableAt (hf.comp _ hc.differentiableAt),T.fderiv,
    fderiv_comp _ hf hc.differentiableAt] at hv
  have hu : T (fderiv ℂ g 0 a) = T (fderiv ℂ (f ∘ D.g) 0 b) := by
    have hfd : DifferentiableAt ℂ f (D.g 0) := D.center.symm ▸ hf
    rw [fderiv_comp _ hfd D.analytic.differentiableAt,D.center]
    simpa only [ContinuousLinearMap.comp_apply,he] using hv
  have hh := congrArg (velocity (scalarPart (g 0)) (matrixPart (g 0))) hu
  exact hh

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
