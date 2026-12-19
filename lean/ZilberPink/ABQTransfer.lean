import ZilberPink.ABQRows

/-!
# Transferring a row index bound

If the new lattice is isomorphic to the fixed lattice and
its rows include those from a subgroup of index N, then
the index of the new enlargement grows at most as a
constant times N to the square of the lattice rank.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

def subgroupCost (q N t : ℕ) : ℕ := ((Nat.log 2 N + 2)*q + t)*q

theorem pow_cost_le (q N t : ℕ) (hi : N ≠ 0) :
    2^(subgroupCost q N t) ≤ 2^((2*q+t)*q)*N^(q^2) := by
  rw [show subgroupCost q N t = (2*q+t)*q+(Nat.log 2 N)*(q^2) by unfold subgroupCost; ring,pow_add]
  refine Nat.mul_le_mul_left _ ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hi) _

variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

variable {F Ξ : Type} [AddCommGroup F] [Module R F] [Group Ξ] (B : Action Ξ F) (f : E ≃ₗ[R] F)

def IncludesRows (H : Subgroup Γ) : Prop := ∀ g ∈ H, ∃ j, ∀ x, B.row j (f x) = A.row g x

theorem transfer_separates {H : Subgroup Γ} (ha : (A.restrict H).Separates) (hf : A.IncludesRows B f H) :
    B.Separates := by
  intro x hx
  obtain ⟨v,rfl⟩ := f.surjective x
  rw [ha v (fun g => ?_),map_zero]
  obtain ⟨j,hj⟩ := hf g.val g.property
  exact (hj v).symm.trans (hx j)

theorem transfer_clearing {H : Subgroup Γ} {s : ℕ} (hc : multiples (Dual R E) s ≤ (A.restrict H).rows)
    (hf : A.IncludesRows B f H) : multiples (Dual R F) s ≤ B.rows := by
  let L := f.symm.toLinearMap.dualMap
  have hh : (A.restrict H).rows ≤ B.rows.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨j,hj⟩ := hf g.val g.property
    have he : L ((A.restrict H).row g) = B.row j := by
      ext x
      change A.row g.val (f.symm x) = B.row j x
      rw [← hj,f.apply_symm_apply]
    change L ((A.restrict H).row g) ∈ B.rows
    rw [he]
    exact B.row_mem j
  rintro _ ⟨v,rfl⟩
  have he : L (v.comp f.toLinearMap) = v := by
    ext x
    exact congrArg v (f.apply_symm_apply x)
  change (2:R)^s • v ∈ B.rows
  rw [← he,← map_smul]
  exact hh (hc ⟨_,rfl⟩)

variable [Module.Free R E] [Module.Finite R E]

theorem uniform_index (h : A.FiniteSeparates) :
    ∃ t : ℕ, ∀ (H : Subgroup Γ), H.index ≠ 0 →
      ∀ {F Ξ : Type} [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F] [Group Ξ]
        (B : Action Ξ F) (f : E ≃ₗ[R] F), A.IncludesRows B f H →
          B.embedding.range.toAddSubgroup.index ≤ 2^(subgroupCost (finrank R E) H.index t) := by
  obtain ⟨t,ht⟩ := A.uniform_clearing h
  refine ⟨t,fun H hi F Ξ _ _ _ _ _ B f hf => ?_⟩
  have hs := A.transfer_separates B f (h H hi) hf
  have hle := B.index_le_of_clearing hs (A.transfer_clearing B f (ht H hi) hf)
  rwa [← f.finrank_eq] at hle

end Action

end
end ZilberPink.DyadicOrbit
