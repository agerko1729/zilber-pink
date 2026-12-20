import ZilberPink.RealizedFamilyProfile

/-!
# Joint holomorphy of the varying flag frame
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

theorem coefficient_analytic (hc : AnalyticAt ℂ C.g t) (D : Ring h) :
    AnalyticAt ℂ (fun z => Specialization.value (source C z) D) t :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp ((analytic_base _ _ _).comp hc)) D

theorem evaluation_analytic (hc : AnalyticAt ℂ C.g t) (D : Polynomial (Ring h)) (z : ℂ) :
    AnalyticAt ℂ (fun p : Vec n × ℂ => (D.map (Specialization.value (source C p.1))).eval p.2) (t,z) := by
  induction D using Polynomial.induction_on' with
  | add U V hu hv =>
    simp only [Polynomial.map_add,Polynomial.eval_add]
    exact hu.fun_add hv
  | monomial i c =>
    simp only [Polynomial.map_monomial,Polynomial.eval_monomial]
    have h₁ : AnalyticAt ℂ (Prod.fst : Vec n × ℂ → Vec n) (t,z) := analyticAt_fst
    exact ((coefficient_analytic hc c).comp_of_eq h₁ rfl).fun_mul (analyticAt_snd.pow i)

theorem flags_analytic (hc : AnalyticAt ℂ C.g t) (B : FamilyMatrix h r) (z : ℂ) :
    AnalyticAt ℂ (flags C B) (t,z) := by
  have he : flags C B = fun y => ∑ i, ∑ j, flags C B y i j • (Matrix.single i j 1 : Mat r) := by
    funext y
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (evaluation_analytic hc (B i j) z).smul analyticAt_const

theorem active_analytic (C : Specialization.Chart p n) (W : Slots d l → Ring h) :
    AnalyticAt ℂ (active C (basis W)) 0 :=
  analyticAt_pi_iff.mpr fun i => (marked_regular (w := basis W) (fun j => value_regular C (W j)) i).analyticAt C.analytic

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
