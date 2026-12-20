import ZilberPink.FreeMarkingSeparation

/-!
# Leaves with a freely varying de Rham frame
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

/-- The same finite tuple of returns tests the full kernel and
separates points when only the unmarked data are algebraic. -/
def MarkedChart (C : Specialization.Chart p n) (w : Vec h → Space d l)
    (v : Vec h → Fin l → ℂ) (x : punctured P) :=
  let g := active C w
  let u := v ∘ source C
  ∃ (S : Set (Path x x)) (_ : Fintype S), ArithmeticLeaves C (returns S g) ∧
    UnmarkedSeparation (returns S g) C ∧ ConstantRank.ProductChart (returns S g) 0 ∧
      ∀ᶠ t in 𝓝 0, OnProfile g u t ∧ MovingTests (punctures u t) x S ∧ AnalyticAt ℂ (returns S g) t ∧
        (fderiv ℂ (returns S g) t).toLinearMap.ker = (tangentMap g x.val t).ker

theorem marked_chart (hc : C.Regular) (hI : Saturated (markingSlots h r) p)
    (hw : ∀ i, RegularOverAlgebraics C.g (fun t => w (source C t) i))
    (hv : ∀ i, RegularOverAlgebraics C.g (fun t => v (source C t) i))
    (h : OnProfile (active C w) (v ∘ source C) 0) (he : punctures (v ∘ source C) 0 = P)
    (x : punctured P) (hx : IsAlgebraic ℚ x.val) : MarkedChart C w v x := by
  obtain ⟨S,hS,ha,hc,hp⟩ := monodromy_leaves (g := active C w) (u := v ∘ source C)
    hc (marked_regular hw) hv h he x hx
  letI := hS
  exact ⟨S,hS,ha,unmarked_separation hI ha (hp.mono fun _ h => ⟨h.1,h.2.1⟩),hc,hp⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
