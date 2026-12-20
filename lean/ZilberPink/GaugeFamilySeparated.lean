import ZilberPink.GaugeFamilyArithmetic
import ZilberPink.BoundaryFamilyRankPacket
import ZilberPink.QPGeneric
import ZilberPink.TupleOrbits

/-!
# Separated conjugates of the original tuple near a gauge to an arithmetic connection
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

open GaugeFamily
variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

variable {f : Vec h → Vec q}

theorem conjugate_separated {y z : Vec q} (h : Separation.SeparatedOn (parameterClosure y) z) :
    ∃ σ : ArithmeticAut, σ ∘ y = z := by
  apply Specialization.exists_arithmeticAut _ (h.specializes (show y ∈ parameterClosure y from fun _ _ hp => hp))
  intro p hp
  rw [MvPolynomial.eval₂_eq_eval_map] at hp ⊢
  exact h.1 _ (Chow.algebraic_map p) hp

def HodgeChart.separatedPoint (H : HodgeChart C W Q B v e V x N S) (f : Vec h → Vec q) (y : Vec n) :=
  BettiLevel S C W Q e V N y ∧ H.supports y ∧
    Separation.SeparatedOn (parameterClosure (f (source C 0))) (f (source C y)) ∧
    ∃ σ : ArithmeticAut, σ ∘ f (source C 0) = f (source C y)

/-- The genericity and quantitative estimate refer to the projected
central tuple. No frame, period, filtration or auxiliary coordinate
is required to be algebraic at t. -/
theorem HodgeChart.separated_gauge (hx : IsAlgebraic ℚ x.val)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      (∀ p ∈ H.deleted t, IsAlgebraic ℚ p) → HasGauge (H.deleted t) (H.equation t) x.val →
      ∃ᶠ y in 𝓝 t, H.separatedPoint f y := by
  filter_upwards [H.arithmetic_near hx,eventually_eventually_nhds.mpr (H.separated_near hf)] with t ha hs hl hp hg
  intro hn
  obtain ⟨z,⟨hl,_,hz⟩,hs,hn⟩ := ((ha hl hp hg).and_eventually (hs.and (eventually_eventually_nhds.mpr hn))).exists
  obtain ⟨y,⟨hy,hv,he⟩,hn⟩ := ((hs hl hz).and_eventually hn).exists
  exact hn ⟨hy,hv,he,conjugate_separated he⟩

theorem HodgeChart.separated_connection (hx : IsAlgebraic ℚ x.val)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      (∀ p ∈ H.deleted t, IsAlgebraic ℚ p) →
      HasArithmeticEquation (H.deleted t) (H.equation t) → ∃ᶠ y in 𝓝 t, H.separatedPoint f y := by
  filter_upwards [H.separated_gauge hx hf,H.gauge_of_connection] with t h hg hl hp ha
  exact h hl hp (hg ha)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
