import ZilberPink.ABGSmith

/-!
# Dual indices in the orbit lattice

Smith coordinates on the row inclusion and its dual give the
same index. A power of two with this exponent clears the
enlargement. This calculation places no uniform upper bound
on the exponent.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E) [Module.Free R E] [Module.Finite R E]

theorem exists_index (h : A.Separates) :
    ∃ t : ℕ, A.rows.toAddSubgroup.index = 2^t ∧ A.embedding.range.toAddSubgroup.index = 2^t ∧
      multiples (Dual R E) t ≤ A.rows ∧ multiples A.Enlargement t ≤ A.embedding.range ∧
      (multiples A.Enlargement t).toAddSubgroup.relIndex A.embedding.range.toAddSubgroup * 2^t =
        2^(t * finrank R E) := by
  let q := (finBasis R E).dualBasis
  have hr : finrank R A.rows = finrank R (Dual R E) :=
    (A.rows_finrank h).trans (finBasis R E).toDualEquiv.finrank_eq
  let b := Submodule.smithNormalFormBotBasis q hr
  let c := Submodule.smithNormalFormTopBasis q hr
  let a := Submodule.smithNormalFormCoeffs q hr
  have ha : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero q hr
  have he : ∀ i, (b i).val = a i • c i := Submodule.smithNormalFormBotBasis_def q hr
  have hd₁ (x : A.rows) (i) : c.equivFun (A.rows.subtype x) i = a i * b.equivFun x i :=
    diagonal_of_basis (E := A.rows) A.rows.subtype b c a he x i
  have h₁ := diagonal_index (E := A.rows) A.rows.subtype b.equivFun c.equivFun a ha hd₁
  rw [Submodule.range_subtype] at h₁
  let X := (Module.evalEquiv R E).trans c.dualBasis.equivFun
  let Y := b.dualBasis.equivFun
  have hd (x : E) (i) : Y (A.embedding x) i = a i * X x i := by
    simp only [X,Y,LinearEquiv.trans_apply,Basis.dualBasis_equivFun,embedding_apply,he,LinearMap.smul_apply,
      smul_eq_mul,Module.evalEquiv_apply,Dual.eval_apply]
  have h₂ := diagonal_index A.embedding X Y a ha hd
  let t := ∑ i, (a i).valuation
  refine ⟨t,h₁.1,h₂.1,h₁.2,h₂.2,?_⟩
  have hl : (multiples A.Enlargement t).toAddSubgroup ≤ A.embedding.range.toAddSubgroup := h₂.2
  have hi := AddSubgroup.relIndex_mul_index hl
  rw [h₂.1,multiples_index Y,Fintype.card_fin] at hi
  exact hi

/-- Any independent estimate clearing the row lattice gives
a bound with linear dependence on the lattice rank. -/
theorem index_le_of_clearing (h : A.Separates) {m : ℕ} (hc : multiples (Dual R E) m ≤ A.rows) :
    A.embedding.range.toAddSubgroup.index ≤ 2^(m * finrank R E) := by
  obtain ⟨t,h₁,h₂,_⟩ := A.exists_index h
  rw [h₂,← h₁]
  have hl : (multiples (Dual R E) m).toAddSubgroup ≤ A.rows.toAddSubgroup := hc
  have hi := AddSubgroup.relIndex_mul_index hl
  rw [multiples_index (finBasis R E).dualBasis.equivFun,Fintype.card_fin] at hi
  exact Nat.le_of_dvd (pow_pos (by decide) _) (dvd_of_mul_left_eq _ hi)

end Action

end
end ZilberPink.DyadicOrbit
