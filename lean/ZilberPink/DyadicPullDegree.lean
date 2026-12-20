import ZilberPink.DyadicPullCriterion
import ZilberPink.SpectrumCoverDegree

/-! A Belyi polynomial gives a degree bound for the required three-point tests. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Arithmetic

/-- The same lists work for every arithmetic puncture set, every choice of
polynomial Belyi cover, and independently for the two arithmetic tests. -/
theorem exists_tests_by_degree {y : Space Fricke.points} (hy : IsAlgebraic ℚ (planePoint y).val) :
    ∃ L : ∀ n, Finset (Variation (model Fricke.points) n),
      (∀ n W, W ∈ L n → PrimitiveResidual y W) ∧
      ∀ (P Q : Finset ℂ) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (_ : P ⊆ Q)
        (_ : ∀ t ∈ Q, IsAlgebraic ℚ t) (C : PolynomialCover Q {0,1})
        (x : Space P) (hx : IsAlgebraic ℚ (planePoint x).val) (r : ℕ) (V : Variation (model P) r),
        let N := (C.poly.natDegree * r)^2
        ((∀ n ≤ N, ∀ W ∈ L n, ArithmeticConnection W) → ArithmeticConnection V) ∧
        ((∀ n ≤ N, ∀ W ∈ L n, HodgeReturns algebraic_zero_one hy W) → HodgeReturns hp hx V) := by
  obtain ⟨L,hL,h⟩ := exists_primitive_residual_tests hy
  refine ⟨L,hL,fun P Q hp hs hq C x hx r V => ?_⟩
  obtain ⟨q,⟨R⟩⟩ := C.regular.exists_directImageCharts C.cover ((model {0,1}).point y) (C.finite y)
  let W := V.pullback (inclusion_regular hs)
  let U := R.push W
  let N := (C.poly.natDegree * r)^2
  have hb : U.monodromyDimension y ≤ N := calc
    _ ≤ Module.finrank ℂ (Mat (q*r)) := Submodule.finrank_le _
    _ = (q*r)^2 := by simp [Mat,Module.finrank_matrix,pow_two]
    _ ≤ N := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (ScottMotion.sheet_count_le_degree C R)) 2
  exact ⟨fun a => (ArithmeticConnection.iff_restrict hq hp hs).mpr
    (ArithmeticConnection.of_push hq algebraic_zero_one C R W ((h N).1.mp a _ U hb)),
    fun b => hodgeReturns_of_belyi hp hx hs hq C R ((h N).2.mp b _ U hb)⟩

end
end ZilberPink.RiemannCover
