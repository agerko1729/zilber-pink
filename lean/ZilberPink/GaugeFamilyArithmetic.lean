import ZilberPink.GaugeFamilyApprox
import ZilberPink.GaugeFamilyCorrect

/-!
# Algebraic representatives on the same level and the same punctured line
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

def HodgeChart.deleted (_H : HodgeChart C W Q B v e V x N S) := punctures (v ∘ source C)

def HodgeChart.equation (_H : HodgeChart C W Q B v e V x N S) (t : Vec n) (z : ℂ) :=
  system d l (active C (basis W) t,z)

/-- An isomorphism of unfiltered connections over a fixed arithmetic
punctured line suffices. The change of basis, the marked
monodromies, the polarization and the flag need not descend. -/
theorem HodgeChart.arithmetic_near (hx : IsAlgebraic ℚ x.val) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      (∀ p ∈ H.deleted t, IsAlgebraic ℚ p) → HasGauge (H.deleted t) (H.equation t) x.val →
      ∃ᶠ y in 𝓝 t, BettiLevel S C W Q e V N y ∧ H.deleted y = H.deleted t ∧
        ∀ i, IsAlgebraic ℚ (source C y i) := by
  filter_upwards [good C,H.correct hx,eventually_eventually_nhds.mpr H.nearby] with t ht hc hh hl hp hg
  obtain ⟨L,hL,hg'⟩ := hc hl
  have ht' := hh.self_of_nhds
  have h := return_approx H.marking ht hp ht'.1.denominator ht'.1.frame ht'.2.1 hg
  intro hn
  obtain ⟨z,⟨hz,he,hm⟩,hd,hr,hn⟩ := (h.and_eventually (hh.and (hg'.and (hL.eventually hn)))).exists
  obtain ⟨hu,hb⟩ := hr hm
  have hv : H.deleted (L z) = H.deleted z := by simp only [HodgeChart.deleted,punctures,Function.comp_apply,hb]
  exact hn ⟨hu,hv.trans (same_poles (hd.1.denominator.symm.trans he)),by rwa [hb]⟩

/-- Some variation realizing this equation admits an unfiltered
arithmetic logarithmic realization. -/
def HasArithmeticEquation (P : Finset ℂ) (A : ℂ → Mat r) :=
  ∃ U : Variation (AffineLine.model P) r, Nonempty (Realization U A) ∧ ArithmeticConnection U

theorem split_gauge {P' : Finset ℂ} {Y : Space d l} {z : ℂ}
    (hd : scalarPart Y = polePolynomial P') (hn : NormalSplit P' (fun t => system d l (Y,t)) d)
    (hz : z ∉ P') (h : HasArithmeticEquation P' (fun t => system d l (Y,t))) :
    HasGauge P' (fun t => system d l (Y,t)) z := by
  obtain ⟨U,h,ha⟩ := h
  exact of_arithmetic h.some (central_clears Y hd) hn.fitted.logarithmicEnds ha ⟨z,hz⟩

theorem HodgeChart.gauge_of_connection : ∀ᶠ t in 𝓝 0,
    HasArithmeticEquation (H.deleted t) (H.equation t) → HasGauge (H.deleted t) (H.equation t) x.val :=
  by
    filter_upwards [H.nearby] with t ht
    unfold HodgeChart.deleted HodgeChart.equation
    exact split_gauge (Y := active C (basis W) t) (P' := punctures (v ∘ source C) t) (z := x.val)
      ht.1.denominator ht.1.normal ht.2.1.mark

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
