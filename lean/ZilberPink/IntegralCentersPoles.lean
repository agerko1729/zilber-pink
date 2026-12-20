import ZilberPink.IntegralCentersApproach

/-!
# Countably many puncture sets from isolated polarized presentations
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

/-- A witness includes a polarized integral variation on the stated
punctured line in the specified frame. -/
def IsolatedPolarized (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ) (z : ℂ) (y : Vec (h+r*r)) : Prop :=
  let A := GaugeFamily.coeff W (base h r y)
  let D := punctures v (base h r y)
  IsolatedData W v z y ∧ NormalSplit D A d ∧
    (∃ (B : ℂ → Mat r) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ),
      PolarizedRealization D A B z (FrameTuple.matrix h r y) w a Q) ∧
    scalarPart (basis W (base h r y)) = polePolynomial D

def isolatedPunctures (d : Fin r → ℤ) (l b q : ℕ) (z : ℂ) : Set (Finset ℂ) :=
  (punctures (polesOf d l b q) ∘ base (size d l b q) r) ''
    {y | IsolatedPolarized (primary d l b q) (polesOf d l b q) z y}

def isolatedConfigurations : Set (Finset ℂ) :=
  ⋃ (r : ℕ) (d : Fin r → ℤ) (l : ℕ) (b : ℕ) (q : ℕ) (z : k₀), isolatedPunctures d l b q z

theorem countable_isolatedConfigurations : isolatedConfigurations.Countable := by
  haveI : Countable k₀ :=
    ((Algebraic.countable ℚ ℂ).mono (show (k₀ : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from
      fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  refine countable_iUnion fun r => countable_iUnion fun d => countable_iUnion fun l =>
    countable_iUnion fun b => countable_iUnion fun q => countable_iUnion fun z => ?_
  let W := primary d l b q
  let v := polesOf d l b q
  apply ((countable_isolatedData W v z).image (punctures v)).mono
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy.1,rfl⟩,rfl⟩

/-- Open arithmetic assertion about a single countable set. -/
def AlgebraicIsolatedPoles : Prop :=
  ∀ D ∈ isolatedConfigurations, ∀ z ∈ D, IsAlgebraic ℚ z

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

include H in
theorem HodgeChart.approach_isolated_polarized (hx : IsAlgebraic ℚ x.val) :
    ∃ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t ∧ IsolatedPolarized W v x.val (unmark N (C.g t)) := by
  apply ((H.approach_isolated hx).and_eventually (H.nearby.and H.supports_near)).mono
  rintro t ⟨⟨hl,hi⟩,hn,hv⟩
  refine ⟨hl,hi,?_⟩
  rw [base_unmark]
  refine ⟨hn.1.normal,⟨fun z => flags C B (t,z),V.weight,V.label,form V x,?_⟩,hn.1.denominator⟩
  rw [unmark,changeMark,matrix_pack]
  exact hv hl


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
