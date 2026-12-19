import ZilberPink.RiemannMomentArray
import ZilberPink.PeriodRationalProjection

/-!
# Polynomial dependence of the moment identities on all their data
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

open AffineTest
variable {I : Type}

theorem expression_value {a : (I → ℂ) → Param n m} {t w : (I → ℂ) → ℂ}
    (h : ∀ j, Expression (fun x => a x j)) (ht : Expression t) (hw : Expression w) (b : Entry n) :
    Expression (fun x => value (a x) b (t x) (w x)) := by
  choose p hp using h
  obtain ⟨q,hq⟩ := ht
  obtain ⟨r,hr⟩ := hw
  refine ⟨value p b q r,fun x => ?_⟩
  have he : MvPolynomial.eval x ∘ p = a x := funext fun i => (hp i x).symm
  rw [map_value,he,← hq,← hr]

theorem expression_form {v : (I → ℂ) → Rows d n ℂ} {w : (I → ℂ) → ℂ}
    (h : ∀ i j, Expression (fun x => v x i j)) (hw : Expression w) (b : Entry n) :
    Expression (fun x => form (v x) b (w x)) := by
  choose p hp using h
  obtain ⟨q,hq⟩ := hw
  refine ⟨form p b q,fun x => ?_⟩
  have he : convertRows (MvPolynomial.eval x) p = v x := funext fun i => funext fun j => (hp i j x).symm
  rw [map_form,he,← hq]

theorem test_distinct {v : (I → ℂ) → Rows d n ℂ}
    (h : ∀ i k, Expression (fun x => v x i k)) : Test {x | ∃ k, Injective (fun i => v x i k)} := by
  refine Test.exists' fun k => Test.forall' fun i => Test.forall' fun j => ?_
  by_cases he : i = j
  · have ht : {x | v x i k = v x j k → i = j} = {x | v x i k = v x i k} := by simp [he]
    rw [ht]
    exact Test.eq (h i k) (h i k)
  have ht : {x | v x i k = v x j k → i = j} = {x | v x i k = v x j k}ᶜ := by ext; simp [he]
  rw [ht]
  exact (Test.eq (h i k) (h j k)).compl

end Moments

end
end ZilberPink.RiemannCover
