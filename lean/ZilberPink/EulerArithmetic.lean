import ZilberPink.EulerRegular
import ZilberPink.EulerExamples
import ZilberPink.EulerFlag

/-!
# Arithmetic charts on the actual moving adjoint of an elliptic pair
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open AffineLine Fuchsian

namespace Parameter

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}
    (hA : A.LinearEnds a b) (hB : B.LinearEnds c d) {x y z : Space P} {hs : (model P).Smooth}
    (hL : A.variation.HasUnipotentLoop B.variation x) (hR : B.variation.HasUnipotentLoop A.variation y)
    (D : (A.variation.directSum B.variation rfl).MonodromySplit hs z)

theorem movingRealization_flag :
    ∃ F : Mat D.s, F.det ≠ 0 ∧ (∀ i j, IsAlgebraic ℚ (F i j)) ∧
      ∀ u p, (movingRealization hA hB hL hR D).filtration u p = step D.moving.variation.label F p := by
  let C := movingRealization hA hB hL hR D
  let W := D.moving.variation
  let T := C.C z (coord z) * W.H z z
  have hd : T.det ≠ 0 := by
    unfold T
    rw [Matrix.det_mul]
    exact mul_ne_zero (C.det z) (W.polarized z z (W.covers z)).basis
  have he (p : ℤ) := (C.filtration_step z p).symm.trans (movingRealization_filtration hA hB hL hR D z p)
  obtain ⟨F,hf,hg,ht⟩ := D.E.exists_algebraic_flag _ _ T hd he
  exact ⟨F,hf,hg,fun u p => (movingRealization_filtration hA hB hL hR D u p).trans
    ((he p).symm.trans (ht p).symm)⟩

def movingPatch (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d)
    {u : Space P} {m : ℕ} (L : (model P).ImmersedPlot (whole (Space P)) u m) :
    D.moving.variation.ArithmeticPatch L := by
  let h := movingRealization_flag hA hB hL hR D
  exact (movingRealization hA hB hL hR D).arithmeticPatch L h.choose
    h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 (movingSystem_regular hA hB ha hb hc hd D.E L)

end Parameter

def pairMovingPatch {u z : Space triple} (D : pair.MonodromySplit (smooth triple) z) {m : ℕ}
    (L : (model triple).ImmersedPlot (whole (Space triple)) u m) : D.moving.variation.ArithmeticPatch L :=
  Parameter.movingPatch first_ends second_ends first_loop second_loop D isAlgebraic_zero isAlgebraic_one isAlgebraic_one
    (by rw [← one_add_one_eq_two]; exact isAlgebraic_one.add isAlgebraic_one) L

namespace Dilation

def movingPatch {c : ℂ} (h : c ≠ 0) (hp : c ≠ 1) (hm : c ≠ -1) (hc : IsAlgebraic ℚ c)
    {u z : Space (poles c)} (D : (system h).MonodromySplit (smooth (poles c)) z) {m : ℕ}
    (L : (model (poles c)).ImmersedPlot (whole (Space (poles c))) u m) : D.moving.variation.ArithmeticPatch L := by
  have h₂ : IsAlgebraic ℚ (1/2 : ℂ) := by
    rw [one_div,← one_add_one_eq_two]
    exact (isAlgebraic_one.add isAlgebraic_one).inv
  have he : IsAlgebraic ℚ ((1/2 : ℂ)/c) := by
    rw [div_eq_mul_inv]
    exact h₂.mul hc.inv
  exact Parameter.movingPatch (left_ends c) (right_ends h) (independent_loops h hp hm z).1
    (independent_loops h hp hm z).2 D isAlgebraic_zero isAlgebraic_one (h₂.sub he) (h₂.add he) L

end Dilation
end
end ZilberPink.Legendre
