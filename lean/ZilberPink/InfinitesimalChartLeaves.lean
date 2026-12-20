import ZilberPink.InfinitesimalLeaves
import ZilberPink.InfinitesimalArithmeticChart

/-!
# Monodromy leaves on the arithmetic locus of a normalized system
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


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

/-- At an algebraic ordinary marking, the monodromy of a normalized
system on the locus of its arithmetic relations has analytic product
coordinates. Only the central system is required to be normalized. -/
theorem chart_leaves (hc : C.Regular) (hg : ∀ i, RegularOverAlgebraics C.g (fun t => g t i))
    (hu : ∀ i, RegularOverAlgebraics C.g (fun t => u t i))
    (h : OnProfile g u 0) (he : punctures u 0 = P) (x : punctured P) (hx : IsAlgebraic ℚ x.val) :
    ∃ (S : Set (Path x x)) (_ : Fintype S), ConstantRank.ProductChart (returns S g) 0 ∧
      ∀ᶠ t in 𝓝 (0 : Vec n), OnProfile g u t ∧ MovingTests (punctures u t) x S ∧
        AnalyticAt ℂ (returns S g) t ∧
        (fderiv ℂ (returns S g) t).toLinearMap.ker = (tangentMap g x.val t).ker := by
  have ha : AnalyticAt ℂ g 0 := analyticAt_pi_iff.mpr fun i => (hg i).analyticAt C.analytic
  have hb : AnalyticAt ℂ u 0 := analyticAt_pi_iff.mpr fun i => (hu i).analyticAt C.analytic
  have ht := chart_conditions hc hg hu hx h
  obtain ⟨S,hS,h₁,h₂⟩ := stratum_leaves ha hb.continuousAt he
    (ht.mono fun t h => h.1) x (ht.mono fun t h => h.2)
  exact ⟨S,hS,h₁,(ht.mono fun t h => h.1).and h₂⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
