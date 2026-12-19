import ZilberPink.OPSubspaces
import ZilberPink.OJModule

/-!
# Conjugation of directional jets

A field automorphism need not commute with analytic limits.
Only the derivatives at the center are conjugated.
-/

namespace ZilberPink.OrbitDescent.Jet

noncomputable section

variable {r h : ℕ} {B C : Frame r h}

def jetMatrix (B : Frame r h) (l : ℕ) : Matrix (Index l r) (Fin (l * h)) ℂ :=
  fun i j => column B (finProdFinEquiv.symm j) i

theorem range_jetMatrix (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0)
    (hi : LinearIndependent ℂ (B 0).col) (l : ℕ) :
    (jetMatrix B l).mulVecLin.range = jetSpace l B := by
  let e : Fin (l * h) ≃ Index l h := finProdFinEquiv.symm
  rw [Matrix.range_mulVecLin, show (jetMatrix B l).col = column B ∘ e from rfl,
    Set.range_comp, e.surjective.range_eq, Set.image_univ, span_columns hb hi]

def ConjugateDerivatives (σ : ArithmeticAut) (B C : Frame r h) : Prop :=
  ∀ n i j, σ (iteratedDeriv n (fun z => B z i j) 0) = iteratedDeriv n (fun z => C z i j) 0

theorem ConjugateDerivatives.matrix {σ : ArithmeticAut} (H : ConjugateDerivatives σ B C)
    (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0)
    (hc : ∀ i j, AnalyticAt ℂ (fun z => C z i j) 0) (l : ℕ) :
    (jetMatrix B l).map σ = jetMatrix C l := by
  ext i j
  change σ (column B (finProdFinEquiv.symm j) i) = column C (finProdFinEquiv.symm j) i
  rw [column_apply hb, column_apply hc]
  split
  · rw [coeff, coeff, map_div₀, map_natCast, H]
  · exact map_zero σ

theorem ConjugateDerivatives.jet {σ : ArithmeticAut} (H : ConjugateDerivatives σ B C)
    (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0)
    (hc : ∀ i j, AnalyticAt ℂ (fun z => C z i j) 0)
    (hi : LinearIndependent ℂ (B 0).col) (hj : LinearIndependent ℂ (C 0).col) (l : ℕ) :
    (jetSpace l C : Set (Space l r)) = (fun x => σ ∘ x) '' (jetSpace l B : Set (Space l r)) := by
  rw [← range_jetMatrix hb hi l, ← range_jetMatrix hc hj l, ← H.matrix hb hc l, range_conjugate]

end

end ZilberPink.OrbitDescent.Jet
