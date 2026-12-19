import ZilberPink.ABRFlag
import ZilberPink.PeriodZero

/-!
# The quotient filtration depends only on the source flag

Chart labels and adapted bases can both vary. Inclusion
of all steps of the source flags gives inclusion of all
steps on the polynomial quotient.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Set
noncomputable section

variable {r d : ℕ} (G : Set (Mat r)) {a b : Fin r → ℤ} {B C : Mat r}

private theorem index_le_of_nonzero {T : Mat r} (hT : ∀ i j, a i < b j → T i j = 0)
    {s t : Word r d 1} (h : rho d 1 T s t ≠ 0) : firstIndex b t ≤ firstIndex a s := by
  apply Finset.sum_le_sum
  intro i _
  have hb : Stack.block (act d T) (s i) (t i) ≠ 0 := by
    simpa only [rho,Plucker.power,Fin.prod_univ_one,Subsingleton.elim i 0] using h
  have hA : act d T (s i).1 (t i).1 ≠ 0 := fun he => hb (by simp [Stack.block,he])
  apply Finset.sum_le_sum
  intro j _
  have hp : pad T ((s i).1 j) ((t i).1 j) ≠ 0 :=
    fun he => hA (Finset.prod_eq_zero (Finset.mem_univ j) he)
  cases hs : (s i).1 j <;> cases ht : (t i).1 j <;> simp [pad,hs,ht] at hp ⊢
  exact le_of_not_gt fun hl => hp (hT _ _ hl)

theorem dormant_le_of_step_le (hB : B.det ≠ 0) (h : ∀ p, step b C p ≤ step a B p) (d : ℕ) (p : ℤ) :
    dormant G b C d p ≤ dormant G a B d p := by
  let T := B⁻¹ * C
  have hT (i j) (hij : a i < b j) : T i j = 0 :=
    (mem_step_iff a B (isUnit_iff_ne_zero.mpr hB) _ _).mp (h _ (column_mem_step b C j)) i hij.not_ge
  have he : B * T = C := by unfold T; rw [← mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),one_mul]
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  let v := (rho d 1 T).mulVec (Pi.single t 1)
  have hv : flagMap G C d (Pi.single t 1) = flagMap G B d v := by
    change _ = polynomialMap G d ((rho d 1 B).mulVec ((rho d 1 T).mulVec _))
    rw [Matrix.mulVec_mulVec,← rho_mul,he]
    rfl
  let Q := dormant G a B d p
  change flagMap G C d (Pi.single t 1) ∈ Q
  rw [hv,← (Pi.basisFun ℂ _).sum_repr v,map_sum]
  refine Q.sum_mem fun i _ => ?_
  rw [map_smul,Pi.basisFun_repr,Pi.basisFun_apply]
  by_cases hi : v i = 0
  · rw [hi,zero_smul]; exact Q.zero_mem
  have hne : rho d 1 T i t ≠ 0 := by simpa only [v,Matrix.mulVec_single_one,Matrix.col_apply] using hi
  exact Q.smul_mem _ (Submodule.subset_span ⟨i,ht.trans (index_le_of_nonzero hT hne),rfl⟩)

theorem dormant_eq_of_step_eq (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ p, step a B p = step b C p) (d : ℕ) (p : ℤ) :
    dormant G a B d p = dormant G b C d p :=
  le_antisymm (dormant_le_of_step_le G hC (fun p => (h p).le) d p)
    (dormant_le_of_step_le G hB (fun p => (h p).ge) d p)

end
end ZilberPink.Coordinates.Jets
