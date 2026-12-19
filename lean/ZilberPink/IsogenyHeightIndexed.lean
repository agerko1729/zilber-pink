import ZilberPink.IsogenyHeightExtract
import ZilberPink.IsogenyHeightMarking

/-! # Coordinate projections in a sum of elliptic splittings -/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open UpperCharts Factors HodgeSum Tensor
variable {I K : Type} {u : I → ℂ} {v : K → ℂ} {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}
    {H : Mat r} {B : Mat s} {P : Decomposition a H u} {D : Decomposition b B v}

theorem indexed_single [Nonempty I] {z : ℂ} (hz : 0 < z.im) : Indexed (Decomposition.single (I:=I) hz) := by
  intro i
  refine ⟨id,fun T => ?_⟩
  change (MTQuotient.identity 2).l T = T
  simp [MTQuotient.identity,MTQuotient.l_apply]

theorem Indexed.reindex (h : Indexed P) (f : K → I) (hf : Function.Surjective f) (he : ∀ i, v i = u (f i)) :
    Indexed (P.reindex f hf he) := fun i => h (f i)

theorem byIndex_l (e : Fin s ↪ Fin r) (T : Mat r) : (MTQuotient.byIndex e).l T = T.submatrix e e := by
  ext i j
  simp [MTQuotient.l_apply,MTQuotient.byIndex,Matrix.mul_apply]

private theorem comp_indexed {p : ℕ} (E : MTQuotient s p) (F : MTQuotient r s) (X : Mat r) :
    (E.comp F).l X = E.l (F.l X) := by simp only [MTQuotient.l_apply,MTQuotient.comp,Matrix.mul_assoc]

theorem Indexed.plus (h : Indexed P) (k : Indexed D) : Indexed (P.plus D) := by
  rintro (i|j)
  · obtain ⟨e,he⟩ := h i
    refine ⟨Fin.castAdd s ∘ e,fun T => ?_⟩
    change ((P.q i).comp (projLeft r s)).l T = _
    rw [comp_indexed,he,projLeft,byIndex_l]
    rfl
  obtain ⟨e,he⟩ := k j
  refine ⟨Fin.natAdd r ∘ e,fun T => ?_⟩
  change ((D.q j).comp (projRight r s)).l T = _
  rw [comp_indexed,he,projRight,byIndex_l]
  rfl

theorem weil_block (h : H.det ≠ 0) (k : B.det ≠ 0) :
    weilForm 1 (Fin.append a b) (block Q R) (block H B) =
      block (weilForm 1 a Q H) (weilForm 1 b R B) := by
  have he (X : Mat r) (Y : Mat s) : (block X Y).transpose = block X.transpose Y.transpose := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  rw [weilForm,torus_block _ _ _ h k,block_map,he,block_mul]
  rfl

theorem group_eq_grade {D : Mat r} (h : H.det ≠ 0) (k : D.det ≠ 0)
    (he : grade 1 a H = grade 1 a D) : pointGroup 1 a H = pointGroup 1 a D := by
  apply Set.Subset.antisymm
  · apply ((rational_pointGroup 1 a D k).grade_mem_iff h k (torus_le_pointGroup ..)).mp
    rw [he]
    exact grade_mem_lie 1 a D k
  apply ((rational_pointGroup 1 a H h).grade_mem_iff k h (torus_le_pointGroup ..)).mp
  rw [← he]
  exact grade_mem_lie 1 a H h

end
end ZilberPink.Legendre.IsogenyHeight
