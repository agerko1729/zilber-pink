import ZilberPink.GaugeGenericTuple
import ZilberPink.TranscendentalDerivative

/-!
# Free coordinates on an arithmetic relation locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace FreeCoordinates

open Specialization MvPolynomial
local notation "K" => algebraicClosure ℚ ℂ
variable {h n : ℕ} (I : Finset (Fin h)) {p x y z : Vec h}

def fill (x y : Vec h) (i : Fin h) := if i ∈ I then y i else x i

theorem fill_self (x : Vec h) : fill I x x = x := by funext i; simp [fill]

theorem fill_twice (x y z : Vec h) : fill I (fill I x y) z = fill I x z := by
  funext i; by_cases hi : i ∈ I <;> simp [fill,hi]

theorem analytic_fill (x z : Vec h) : AnalyticAt ℂ (fill I x) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i ∈ I
  · simpa only [fill,if_pos hi] using analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := z)) i
  simpa only [fill,if_neg hi] using (show AnalyticAt ℂ (fun _ => x i) z from analyticAt_const)

theorem fixed_specialization (hp : Specialization.Specializes p x) (hy : ∀ i, IsAlgebraic ℚ (y i)) :
    Specialization.Specializes (fill I p y) (fill I x y) := by
  let v : Fin h → MvPolynomial (Fin h) K := fun i =>
    if i ∈ I then C ⟨y i,mem_algebraicClosure_iff.mpr (hy i)⟩ else X i
  let e := eval₂Hom C v
  have he (t : Vec h) : (value t).comp e = value (fill I t y) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e,value]
    intro i
    by_cases hi : i ∈ I <;> simp [e,v,value,hi,fill]
  intro q hq
  change value (fill I x y) q = 0
  rw [← he]
  apply hp (e q)
  exact (DFunLike.congr_fun (he p) q).trans hq

/-- The entire locus of the arithmetic relations, including special
points, admits arbitrary replacement of these coordinates. -/
def Saturated (I : Finset (Fin h)) (p : Vec h) :=
  ∀ x y, Specialization.Specializes p x → Specialization.Specializes p (fill I x y)

theorem saturated_of_center (H : ∀ y, Specialization.Specializes p (fill I p y)) : Saturated I p := by
  intro x y hx q hq
  have hf : Continuous (fun z => value (fill I x z) q) :=
    (continuous_value q).comp (continuous_iff_continuousAt.mpr fun z => (analytic_fill I x z).continuousAt)
  refine (isClosed_eq hf continuous_const).closure_subset (closure_mono ?_ (algebraic_dense y))
  exact fun z hz => fixed_specialization I hx hz.1 q (H z q hq)

end FreeCoordinates
end
end ZilberPink.Coordinates
