import ZilberPink.ArithmeticFramePID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Module
variable {R I J X : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Fintype I] [Fintype J] {m : ℕ}

def Detects (e : X → R →+* ℂ) : Prop := ∀ a ≠ (0:R), ∃ x, e x a ≠ 0

/-- Uniformly extract exactly m columns using combinations over R.
Only the pairings D*S need to descend to the principal ideal domain. -/
theorem exists_frame {e : X → R →+* ℂ} (he : Detects e)
    {S : X → Matrix (Fin m) I ℂ} {D : X → Matrix J (Fin m) ℂ}
    (hS : ∀ x, Surjective (S x).mulVec) (hD : ∀ x, Injective (D x).mulVec)
    (A : Matrix J I R) (hA : ∀ x, A.map (e x) = D x * S x) :
    ∃ C : Matrix I (Fin m) R, ∀ x, (S x * C.map (e x)).det ≠ 0 := by
  classical
  obtain ⟨k,B,C,U,a,hu,hv,ha⟩ := factor A
  let T := fun x => S x * B.map (e x)
  have hs (x : X) : Surjective (T x).mulVec := by
    have hw := congrArg (fun H : Matrix J I R => H.map (e x)) hu
    simp only [Matrix.map_mul,hA,Matrix.mul_assoc] at hw
    intro y
    obtain ⟨v,rfl⟩ := hS x y
    refine ⟨(C.map (e x)).mulVec v,hD x ?_⟩
    simpa only [T,Matrix.mulVec_mulVec,Matrix.mul_assoc] using congrArg (fun H => H.mulVec v) hw
  obtain ⟨x,hx⟩ := he (∏ i, a i) (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))
  rw [map_prod,Finset.prod_ne_zero_iff] at hx
  have hj : Injective (T x).mulVec := by
    have hb : (diagonal a).map (e x) = diagonal (e x ∘ a) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    have ht := congrArg (fun H : Matrix (Fin k) (Fin k) R => H.map (e x)) hv
    simp only [Matrix.map_mul,hA,Matrix.mul_assoc,hb] at ht
    intro y z hy
    have h := congrArg (fun v => (U.map (e x)).mulVec ((D x).mulVec v)) hy
    simp only [T,Matrix.mulVec_mulVec,ht] at h
    funext i
    apply mul_left_cancel₀ (hx i (Finset.mem_univ i))
    simpa only [Matrix.mulVec_diagonal,Function.comp_apply] using congrFun h i
  have hk : k = m := by
    have hi := LinearMap.finrank_le_finrank_of_injective (f := (T x).mulVecLin) hj
    have ht := LinearMap.finrank_le_finrank_of_surjective (f := (T x).mulVecLin) (hs x)
    simpa using hi.antisymm ht
  subst k
  exact ⟨B,fun y => ((isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp (hs y))).ne_zero⟩

end
end ZilberPink.ArithmeticFrame
