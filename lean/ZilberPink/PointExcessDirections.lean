import ZilberPink.PointExcessTest
import ZilberPink.PointWitnessLie

/-!
# A tensor height criterion at points of large excess

For each tested input a single bound must hold at all its
tested smooth points. There is no uniformity requirement
across the inputs or in the number of factors used in proof.
-/

namespace ZilberPink.Coordinates.PointExcess

open Set
noncomputable section
variable {A : ModelObj} {r : ℕ} {arith : Prop} {f : ℕ → ℕ}

theorem separators_of_finite {V : Variation A.M r} (h : V.FiniteOptima) (Y : Subvariety A.X)
    {k : ℤ} (hk : 0 < k) : ∃ H, ∀ x ∈ drops arith V Y k, PointSeparator.HasSeparator V Y H x := by
  obtain ⟨H,hH⟩ := V.boundedPairings_of_finite (h _ Y.isClosed)
  refine ⟨H,?_⟩
  rintro x ⟨hx,_,ht⟩
  have hm := sdim_strictMono A.smooth.1
  obtain ⟨Z,hZ,hle,he⟩ := exists_optimal_above sdim V.data.e (inside (Y : Set A.X)) (sdim Y)
    (fun _ h => hm.monotone h) (fun _ _ _ _ h => hm h) (show point x ≤ Y from singleton_subset_iff.mpr hx)
  rw [V.source_defect_point] at he
  exact PointSeparator.of_detector V (hle rfl) (PointSeparator.drop_group V hZ.1 (by omega)) (hH hZ)

theorem directions_of_finite {V : Variation A.M r} (h : V.FiniteOptima) (Y : Subvariety A.X)
    {k : ℤ} (hk : 0 < k) : PointWitness.TestsSmooth V Y (drops arith V Y k) := by
  obtain ⟨H,hH⟩ := separators_of_finite (arith:=arith) h Y hk
  exact PointWitness.testsSmooth_of_covers V Y (PointWitness.covers_of_separators (H:=H) (fun _ hx => hx.1) hH)

def Directions (arith : Prop) (f : ℕ → ℕ) (_ : A.M.StableOverAlgebraics) (V : Variation A.M r) : Prop :=
  ∀ Y, Input arith V Y → PointWitness.TestsSmooth V Y (drops arith V Y (threshold f A r))

theorem test_of_directions (h : CMSweep.MovingComparison (Directions arith f)) : Test arith f := by
  intro d q hq B W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  exact PointWitness.not_dense_of_smooth W.V Y (fun _ hx => hx.1) (h d q hq W z hF hR hI h₁ h₂ h₃ h₄ Y hy)

theorem rationalPointTest_iff_directions (hf : SmallOnRays f) :
    RationalPointTest ↔ CMSweep.MovingComparison (Directions False f) := by
  refine ⟨?_,fun h => (rationalPointTest_iff hf).mpr (test_of_directions h)⟩
  intro h _ q hq B W _ _ _ _ _ _ _ _ Y _
  exact directions_of_finite (h.finiteOptima q hq W.V) Y (by unfold threshold;omega)

theorem arithmeticTest_iff_directions (hf : SmallOnRays f) :
    RationalSweep.ArithmeticTest ↔ CMSweep.MovingComparison (Directions True f) := by
  refine ⟨?_,fun h => (arithmeticTest_iff hf).mpr (test_of_directions h)⟩
  intro h _ q hq B W _ _ _ _ _ _ _ _ Y _
  obtain ⟨H,hH⟩ := PointSeparator.arithmeticHeight_of_competitors W.V (h.competitors (CMSweep.stable_open q hq) W.V) Y
  apply PointWitness.testsSmooth_of_covers
  refine PointWitness.covers_of_separators (H:=H) (fun _ hx => hx.1) ?_
  rintro x ⟨hx,ha,ht⟩
  exact hH x hx (ha trivial) (by unfold threshold at ht;omega)

theorem rationalPointTest_iff_sqrt : RationalPointTest ↔ CMSweep.MovingComparison (Directions False Nat.sqrt) :=
  rationalPointTest_iff_directions smallOnRays_sqrt

end
end ZilberPink.Coordinates.PointExcess
