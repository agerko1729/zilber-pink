import ZilberPink.FilteredPolynomialFamily

/-!
# Persistence of the filtered identities on the entire relation chart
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

variable (C : Specialization.Chart p n) (W : Slots d l → Ring h) (Q B : FamilyMatrix h r)

def data (v : Vec h → Fin l → ℂ) (a : Fin r → ℤ) (u : ℤ) (e : ℕ) (t : Vec n) :=
  FilteredData (punctures (v ∘ source C) t) a u (fun z => system d l (active C (basis W) t,z))
    e (atBase Q (source C t)) (atBase B (source C t))

theorem data_iff {t : Vec n} (hD : OnProfile (active C (basis W)) (v ∘ source C) t) :
    data C W Q B v a u e t ↔
      Conditions a u ((scalarPart W).map (Specialization.value (source C t)))
        (atBase (matrixPart W) (source C t)) e (atBase Q (source C t)) (atBase B (source C t)) ∧
          (evaluate (atBase B (source C t)) 0).det ≠ 0 := by
  rw [denominator,numerator,hD.denominator]
  exact filtered_iff (central_clears _ hD.denominator)

/-- These algebraic conditions persist on the whole chart. They
do not imply that the nearby filtrations are polarized. -/
theorem data_near (hD : ∀ᶠ t in 𝓝 0, OnProfile (active C (basis W)) (v ∘ source C) t)
    (h₀ : data C W Q B v a u e 0) : ∀ᶠ t in 𝓝 0, data C W Q B v a u e t := by
  have h := (data_iff C W Q B hD.self_of_nhds).mp h₀
  have hB := RegularOverAlgebraics.matrix_det (eval_regular C B (x := 0) isAlgebraic_zero)
  filter_upwards [hD,source_specializes C,(hB.analyticAt C.analytic).continuousAt.eventually_ne h.2] with t ht hh hd
  exact (data_iff C W Q B ht).mpr ⟨transfer hh h.1,hd⟩

def atMark (W : Slots d l → Ring h) (Q : FamilyMatrix h r) (e : ℕ) (x : ℂ) (z : Vec h) :=
  ((scalarPart (basis W z)).eval x ^ e)⁻¹ • evaluate (atBase Q z) x

theorem atMark_eq {t : Vec n} (hD : OnProfile (active C (basis W)) (v ∘ source C) t) (x : ℂ) :
    atMark W Q e x (source C t) = overPoles (punctures (v ∘ source C) t) e (atBase Q (source C t)) x := by
  change ((scalarPart (active C (basis W) t)).eval x ^ e)⁻¹ • _ = _
  rw [hD.denominator,eval_polePolynomial,overPoles]

theorem atMark_regular {x : ℂ} (hx : IsAlgebraic ℚ x) (hd : (scalarPart (basis W (source C 0))).eval x ≠ 0) :
    ArithmeticKernel.Regular C (atMark W Q e x ∘ source C) := by
  have ht := at_regular C ((scalarPart W)^e) hx
  simp only [Polynomial.map_pow,Polynomial.eval_pow,scalar_basis] at ht
  exact fun i j => (ht.inv C.analytic.continuousAt (pow_ne_zero e hd)).mul (eval_regular C Q hx i j)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
