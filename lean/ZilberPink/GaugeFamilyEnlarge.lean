import ZilberPink.GaugeFamilyFix
import ZilberPink.FrameSpecialization

/-!
# Adjoining a model and polynomial comparison to a presentation tuple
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

namespace GaugeFamily

variable {g k : ℕ} {s t : Vec k}

/-- The coefficient entries of both the target and the gauge
become coordinates. Projection recovers the original tuple. -/
theorem enlarge_aux (y : Vec g) (Q B : PolMat r) :
    ∃ (k : ℕ) (s : Vec k) (π : Fin g → Fin k) (U V : FamilyMatrix k r),
      s ∘ π = y ∧ atBase U s = Q ∧ atBase V s = B := by
  obtain ⟨b,hQ,hB⟩ := common_bound Q B
  let d : Fin r → ℤ := 0
  let s := allData (0 : Space d 0) 0 b Q B y
  let π := fun i : Fin g => entryIdx d 0 b g (.inr (.inr i))
  refine ⟨size d 0 b g,s,π,universalQ d 0 b g,universalB d 0 b g,?_,read_Q hQ,read_B hB⟩
  funext i
  exact read_extra (.inr (.inr i))

def embed (π : Fin (h+r*r) → Fin k) (W : Slots d l → Ring h) : Slots d l → Ring k :=
  fun i => MvPolynomial.rename (π ∘ Fin.castAdd (r*r)) (W i)

theorem basis_embed (π : Fin (h+r*r) → Fin k) (W : Slots d l → Ring h) (z : Vec k) :
    basis (embed π W) z = basis W (base h r (z ∘ π)) := by
  funext i
  exact MvPolynomial.eval₂_rename ..

theorem continuous_poly (D : Polynomial (Ring k)) (x : ℂ) :
    Continuous (fun z => (D.map (Specialization.value z)).eval x) := by
  induction D using Polynomial.induction_on' with
  | add U V hu hv =>
    simp only [Polynomial.map_add,Polynomial.eval_add]
    exact hu.add hv
  | monomial i c =>
    simp only [Polynomial.map_monomial,Polynomial.eval_monomial]
    exact (Specialization.continuous_value c).mul continuous_const

theorem continuous_marked (D : FamilyMatrix k r) (P : Finset ℂ) (e : ℕ) (x : ℂ) :
    Continuous (fun z => overPoles P e (atBase D z) x) := by
  exact continuous_const.smul (continuous_pi fun i => continuous_pi fun j => continuous_poly (D i j) x)

end GaugeFamily

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
