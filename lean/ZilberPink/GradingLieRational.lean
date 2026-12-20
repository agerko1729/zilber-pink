import ZilberPink.GradingLieConjugates

/-!
# Rational subspaces and linear dependencies among matrix entries
-/

namespace ZilberPink.Coordinates.GradingLie

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {R : Submodule ℂ (Mat r)}

variable {A X : Mat r}

theorem mem_of_map (hR : RationalSpace R) (hA : A ∈ R) (f : ℂ →ₗ[ℚ] ℂ) : A.map f ∈ R := by
  rw [←FixedSpan.span_fixed R hR] at hA
  suffices ∀ t : ℂ, (t • A).map f ∈ R by simpa using this 1
  induction hA using Submodule.span_induction with
  | mem A h =>
    intro t
    have he : (t • A).map f = f t • A := by
      ext i j
      obtain ⟨a,ha⟩ := rational_of_fixed (fun σ => congrFun (congrFun (h.2 σ) i) j)
      change f (t*A i j) = f t*A i j
      rw [←ha,mul_comm t,mul_comm (f t)]
      simpa only [Algebra.smul_def,show ∀ a : ℚ, algebraMap ℚ ℂ a = (a:ℂ) from fun _ => rfl] using f.map_smul a t
    rw [he]
    exact R.smul_mem _ h.1
  | zero => intro t; simp
  | add u v _ _ hu hv =>
    intro t
    rw [smul_add,Matrix.map_add f (map_add f)]
    exact R.add_mem (hu t) (hv t)
  | smul t X _ h => intro z;rw [smul_smul];exact h _

abbrev Row (r : ℕ) := Fin r × Fin r → ℚ

noncomputable def value (A : Mat r) : Row r →ₗ[ℚ] ℂ where
  toFun c := ∑ i : Fin r × Fin r, c i • A i.1 i.2
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul,Finset.smul_sum]

theorem value_single (A : Mat r) (i j : Fin r) : value A (Pi.single (i,j) 1) = A i j := by
  simp [value,Pi.single_apply,ite_smul]

theorem exists_map_of_ker (h : (value A).ker ≤ (value X).ker) : ∃ f : ℂ →ₗ[ℚ] ℂ, A.map f = X := by
  let C := value A
  let D := value X
  obtain ⟨g,hg⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
  obtain ⟨f,hf⟩ := (D.comp g).exists_extend
  have hu (x : Row r) : f (C x) = D x := by
    refine (LinearMap.congr_fun hf (C.rangeRestrict x)).trans ?_
    have he : C (g (C.rangeRestrict x)) = C x :=
      congrArg Subtype.val (LinearMap.congr_fun hg (C.rangeRestrict x))
    have hk : D (g (C.rangeRestrict x)-x) = 0 := h (show C (g (C.rangeRestrict x)-x) = 0 by rw [map_sub,he,sub_self])
    rwa [map_sub,sub_eq_zero] at hk
  refine ⟨f,Matrix.ext fun i j => ?_⟩
  change f (A i j) = X i j
  simpa only [C,D,value_single] using hu (Pi.single (i,j) 1)

theorem conjugates_of_ker (h : (value A).ker ≤ (value X).ker) : X ∈ conjugates A := by
  obtain ⟨f,rfl⟩ := exists_map_of_ker h
  exact mem_of_map (rational_conjugates A) (mem_conjugates A) f

end
end ZilberPink.Coordinates.GradingLie
