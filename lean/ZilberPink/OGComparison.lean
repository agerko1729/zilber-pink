import ZilberPink.OUGerms
import ZilberPink.ODWeights

/-!
# Applying the scalar comparison to a diagram and its jets

The comparison is needed for all the alternating tests
on every finite subconfiguration, with unbounded powers
and jet orders. The arithmetic proof of this hypothesis
for generated flags is open here.
-/

namespace ZilberPink.OrbitDescent

section

variable {ι J : Type} {ν : J → Type} (W : ∀ j, Submodule ℂ ((ν j × ι) → ℂ))

def PluckerComparison : Prop :=
  ∃ B : ∀ j, Matrix (ν j × ι) (Fin (Module.finrank ℂ (W j))) ℂ,
    (∀ j, LinearIndependent ℂ (B j).col) ∧ (∀ j, (B j).mulVecLin.range = W j) ∧
      ∀ (s : Finset J) (m : ℕ), WedgeComparison (repeated m (joined (fun j : s => pluckerLine (B j))))

theorem PluckerComparison.ratios (h : PluckerComparison W) : PluckerRatios W := by
  obtain ⟨B, hi, he, hr⟩ := h
  exact ⟨B, hi, he, fun s m => (hr s m).ratios⟩

end

namespace Jet

open Filter
open scoped Topology

variable {r : ℕ}

variable {d : ℕ} {I J : Type} {h : I → ℕ} {ν : J → Type} [∀ j, Fintype (ν j)]

theorem germ_map_of_comparison (W : ∀ j, Submodule ℂ ((ν j × Fin r) → ℂ))
    (B : ∀ i, LocalFrame d r (h i)) (hr : PluckerComparison (familySpaces W B))
    (hb : ∀ i, RegularFrame (B i)) (σ : ArithmeticAut) (C : ∀ i, LocalFrame d r (h i))
    (hc : ∀ i, RegularFrame (C i))
    (he : ∀ i (v : Directions d), RationalHorizontalPair σ
      (fun z => B i (z • v.val)) (fun z => C i (z • v.val))) :
    ∃ A : Matrix (Fin r) (Fin r) ℂ, A.det ≠ 0 ∧ MovesSpaces W σ A ∧
      ∀ i, ∀ᶠ x in 𝓝 0, (B i x).mulVecLin.range.map A.mulVecLin = (C i x).mulVecLin.range :=
  exists_germ_map_of_rational W B (PluckerComparison.ratios _ hr) hb σ C hc he

end Jet
end ZilberPink.OrbitDescent
