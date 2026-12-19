import ZilberPink.MOTransport
import ZilberPink.MOIntegral
import ZilberPink.MOMatrixGroup
import ZilberPink.MASquare
import ZilberPink.FATorus

/-!
# A fixed tensor for the full algebraic monodromy group

Monodromy may negate a line detector. Its square is fixed.
Projecting to the even-weight part retains its diagonal entries.
The Tate normalization on this part has no effect on the circle.
-/

namespace ZilberPink.Coordinates

open Tensor Twist

variable {r m k : ℕ}

theorem Twist.rep_circle (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    {t : ℂ} (ht : t ≠ 0) (hs : star t = t⁻¹) :
    rep m k w (torusOperator w a B t) = torusOperator 0 (tag m k w a) (rep m k w B) t := by
  apply (torusOperator_iff _ _ _ (rep_det m k w hB) _ _).mpr
  intro i j
  rw [rep_circle_columns m k hB a ht hs, hs, zero_sub, inv_zpow, zpow_neg, inv_inv,
    mul_assoc, ← zpow_add₀ ht, two_mul]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (D : LineDetector (V.algebraicMonodromy z))

theorem monodromy_fixes_square (e : RationalChange r) (he : e ∈ V.monodromyGroup z) :
    (Twist.rep D.m (D.k + D.k) V.weight e.l).mulVec
        (Twist.proj D.m (D.k + D.k) V.weight (square D.v)) =
      Twist.proj D.m (D.k + D.k) V.weight (square D.v) := by
  rw [rep_proj_square]
  obtain ⟨γ, rfl⟩ := he
  rcases D.sign (V.transportChange_integral γ)
    (mem_matrixClosure (V.monodromyGroup z) ⟨γ, rfl⟩) with h | h
  · rw [h]
  · have hf : square (-D.v) = square D.v := by ext; simp [square]
    rw [h, hf]

theorem finiteOrbit_projected_square :
    (V.tensorVariation D.m (D.k + D.k)).FiniteMonodromyOrbit z
      (Twist.proj D.m (D.k + D.k) V.weight (square D.v)) := by
  apply finiteOrbit_of_fixed
  rintro _ ⟨γ, rfl⟩
  rw [V.tensor_transport]
  exact V.monodromy_fixes_square z D _ ⟨γ, rfl⟩

end Variation
end ZilberPink.Coordinates
