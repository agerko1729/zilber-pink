import ZilberPink.CMHeightBudget
import ZilberPink.CMHeightIntrinsic
import ZilberPink.PointSheetHeight
import ZilberPink.ArithmeticLine

/-!
# Polynomial height witnesses for the Legendre variation
-/

namespace ZilberPink.Legendre

open Coordinates Precision
noncomputable section
open AffineLine

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem CM.maximal_at_singleton {r : ℕ} (V : Variation M r) (x : X) :
    V.dimPointLie x = V.data.g (M.pointsOf (fun _ => x) 0) := by
  obtain ⟨y,hy,hm⟩ := (V.group_isGreatest (M.pointsOf (fun _ => x) 0)).1
  rwa [show y = x from hy] at hm

theorem Parameter.HasDiscriminantBound.point_height {A : Parameter M} (h : A.HasDiscriminantBound)
    (hs : M.Smooth) : A.variation.ArithmeticPointHeightBound Set.univ := by
  let V := A.variation
  obtain ⟨k,hk⟩ := h
  obtain ⟨C,d,hC,h⟩ := A.intrinsicHeight_discriminant
  obtain ⟨N,hN⟩ := CM.absorb_constant C ((k+1)*d)
  let g := V.intrinsicHeight (whole X)
  refine ⟨max N g,fun x _ hx => ?_⟩
  let Z := M.pointsOf (fun _ => x) 0
  let b := pointBudget M x
  have hb : 2 ≤ b := two_le_pointBudget M x
  have hpos : 0 < b := by omega
  change V.intrinsicHeight Z ≤ b^max N g
  by_cases he : A.f x ∈ exceptional
  · apply le_trans _ (Nat.pow_le_pow_right hpos (le_max_left N g))
    apply hN hb
    have hp := mem_discIndex he
    have hm : 1 + (discIndex (A.f x):ℝ) ≤ (b:ℝ)^(k+1) := by
      exact_mod_cast CM.absorb_one hb (hk x hx _ hp)
    rw [pow_mul]
    exact (h (Set.mem_singleton x) (CM.maximal_at_singleton V x) hp).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hC.le)
  · have hh : V.intrinsicHeight Z = g := A.intrinsicHeight_eq_generic hs (Set.mem_singleton x) he
    rw [hh]
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)).trans
      (Nat.pow_le_pow_right hpos (le_max_right N g))

theorem usual_discriminantBound : usual.HasDiscriminantBound := by
  refine usual.discriminantBound_of_coordinates (stable_of_algebraic ?_) ?_
  · intro z hz
    simp only [twice,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
  exact fun x => ⟨0,1,by simp,by simp [usual,shifted]⟩

theorem usual_point_height : usual.variation.ArithmeticPointHeightBound Set.univ :=
  usual_discriminantBound.point_height (smooth twice)

end
end ZilberPink.Legendre
