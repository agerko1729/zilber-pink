import ZilberPink.HodgePatchesCarry

/-!
# A single marked integral system along the entire local level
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

def CarriesEquation (V : Variation (AffineLine.model P) r) (x : punctured P) (S : Set (Path x x))
    (D : Finset ℂ) (A : ℂ → Mat r) :=
  ∃ (U : Variation (AffineLine.model D) r) (y : punctured D) (f : Path x x → Path y y),
    Nonempty (Realization U A) ∧ Transported V x S U y f

def DescendsAt (V : Variation (AffineLine.model P) r) (x : punctured P) (S : Set (Path x x)) (D : Finset ℂ) :=
  ∀ (U : Variation (AffineLine.model D) r) (y : punctured D) (f : Path x x → Path y y),
    Transported V x S U y f → ArithmeticConnection U

variable {D J : Finset ℂ} {U : Variation (AffineLine.model J) r} {y : punctured J} {g : Path x x → Path y y}
    {A : ℂ → Mat r}

theorem CarriesEquation.carries (h : CarriesEquation V x S D A) : Carries V x S D := by
  obtain ⟨U,y,f,_,h⟩ := h
  exact ⟨U,y,f,h⟩

theorem CarriesEquation.descends (h : CarriesEquation V x S D A) (hd : DescendsAt V x S D) :
    HasArithmeticEquation D A := by
  obtain ⟨U,y,f,hU,h⟩ := h
  exact ⟨U,hU,hd U y f h⟩

theorem Transported.carriesEquation (h : Transported V x S U y g) (he : CarriesEquation U y (g '' S) D A) :
    CarriesEquation V x S D A := by
  obtain ⟨T,z,f,hT,he⟩ := he
  exact ⟨T,z,f ∘ g,hT,h.comp he⟩

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

theorem HodgeChart.carries_equation (T : Set (Path x x)) (ht : T.Finite) (hg : Generates T) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → CarriesEquation V x T (H.deleted t) (H.equation t) := by
  filter_upwards [H.moving T ht hg,H.integral_match T ht,H.integral_level,H.supports_near] with t hs hm hi hv hl
  exact transported_of_realized (hv hl) hs (hm hs (hi hl))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
