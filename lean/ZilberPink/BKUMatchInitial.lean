import ZilberPink.BKUMatchJet
import ZilberPink.BKUMatchImplicit
import ZilberPink.BKUMatchFlag

/-!
# Extending flag identities to the algebraic closure of initial states
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open DiskFlow
variable {U : ℂ → Mat r} {W : ℂ → Mat n} {x y : ℂ} {i : Fin n} {j : Fin r}

variable {a : Fin r → ℤ} {b : Fin n → ℤ} {L : ℂ → Retract.Rect n r} {f : ℂ × ℂ → ℂ}
variable (ha : Regular P A) (hb : Regular Q B) (hc : ∀ z ∉ P, AnalyticAt ℂ A z)
    (hx : x ∉ P) (hy : y ∉ Q)
    (hu : AnalyticAt ℂ U x) (hw : AnalyticAt ℂ W y)
    (hU : ∀ᶠ t in 𝓝 x, Fundamental A U t) (hW : ∀ᶠ t in 𝓝 y, Fundamental B W t)

def states (P Q : Finset ℂ) (A : ℂ → Mat r) (B : ℂ → Mat n)
    (a : Fin r → ℤ) (b : Fin n → ℤ) (i : Fin n) (j : Fin r) : Set (Index r n → ℂ) :=
  {w | ∃ H : Segment P Q A B i j, H.run 0 = w ∧ ∀ᶠ t in 𝓝 0, Respects a b (H.T t)}

theorem initial_zero {w : Index r n → ℂ}
    (h : w ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (states P Q A B a b i j))) :
    w (.inr (i,j)) = 0 := by
  let p : MvPolynomial (Index r n) ℂ := MvPolynomial.X (.inr (i,j))
  have hm : p ∈ MvPolynomial.vanishingIdeal ℂ (states P Q A B a b i j) := by
    rintro _ ⟨H,rfl,_⟩
    change MvPolynomial.eval (H.run 0) p = 0
    rw [show p = MvPolynomial.X _ from rfl,MvPolynomial.eval_X]
    exact H.zero.self_of_nhds
  have h' : MvPolynomial.eval w p = 0 := h p hm
  rwa [show p = MvPolynomial.X _ from rfl,MvPolynomial.eval_X] at h'

include ha hb hc in
theorem respects_of_limit (H : Segment P Q A B i j)
    (hs : H.run 0 ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (states P Q A B a b i j))) :
    ∀ᶠ t in 𝓝 0, Respects a b (H.T t) := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
  by_cases h : b k < a l
  · have hu := transfer ha hb hc H k l (S:=states P Q A B a b i j) (by
      rintro v ⟨T,hT,hh⟩
      exact ⟨T,hT,hh.mono fun _ h' => h' k l h⟩) hs
    exact hu.mono fun _ ht _ => ht
  exact .of_forall fun _ ht => (h ht).elim

end
end ZilberPink.CurveMatch
