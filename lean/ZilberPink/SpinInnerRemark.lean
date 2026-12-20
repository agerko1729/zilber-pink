import ZilberPink.SpinInnerNeutral
import ZilberPink.SpinInnerChange
import ZilberPink.SpinInnerAgrees

/-!
# Independence of the marking in the local symmetry test
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

open Infinitesimal
variable {W : Variation (model P) 3} {F B : ℂ → Mat 3} {C : Realization W F}
    {δ : ArithmeticDerivation} {i i' : Space P} {x : ℂ} {j : Fin 3}

theorem Neutral.remark
    (h : Neutral (W.Q i) (highColumn j (C.C i)) (discrepancy δ (C.C i) B) x)
    (hx : x ∉ P) (hg : ∀ᶠ t in 𝓝 x, Agrees C i t) (hg' : ∀ᶠ t in 𝓝 x, Agrees C i' t)
    (ha : AnalyticAt ℂ (C.C i) x) :
    Neutral (W.Q i') (highColumn j (C.C i')) (discrepancy δ (C.C i') B) x := by
  obtain ⟨e,hi,he⟩ := remark_of_agrees C hx hg hg'
  exact h.isometry e hi (highColumn_remark e he j) (discrepancy_remark δ e he ha)

end
end ZilberPink.Fuchsian.SpinSquare
