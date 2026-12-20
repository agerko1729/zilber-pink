import ZilberPink.GradingLieRational

/-!
# The exact linear input for the orbit computation
-/

namespace ZilberPink.Coordinates.GradingLie

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {R : Submodule ℂ (Mat r)}

variable {A X : Mat r}

noncomputable def row (u : Row r) : Mat r →ₗ[ℂ] ℂ where
  toFun X := value X u
  map_add' _ _ := by simp [value,smul_add,Finset.sum_add_distrib]
  map_smul' t X := by
    change (∑ i : Fin r × Fin r, u i • (t • X i.1 i.2)) = t • ∑ i : Fin r × Fin r, u i • X i.1 i.2
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

noncomputable def space (S : Set (Row r)) : Submodule ℂ (Mat r) := ⨅ i ∈ S, (row i).ker

theorem mem_space (S : Set (Row r)) : X ∈ space S ↔ Submodule.span ℚ S ≤ (value X).ker := by
  simp only [space,Submodule.mem_iInf,Submodule.span_le]
  rfl

theorem rational_space (S : Set (Row r)) : RationalSpace (space S) := by
  intro σ X hX
  rw [mem_space] at hX ⊢
  intro c hc
  have hm : value X c = 0 := hX hc
  change ∑ i : Fin r × Fin r, c i • σ (X i.1 i.2) = 0
  change ∑ i : Fin r × Fin r, c i • X i.1 i.2 = 0 at hm
  simpa only [map_sum,Algebra.smul_def,show ∀ a : ℚ, algebraMap ℚ ℂ a = (a:ℂ) from fun _ => rfl,map_mul,map_ratCast,map_zero] using congrArg σ hm

theorem space_eq {S : Set (Row r)} (he : Submodule.span ℚ S = (value A).ker) :
    space S = conjugates A := by
  refine le_antisymm (fun X hx => conjugates_of_ker ?_) (conjugates_le (rational_space S) ?_)
  · exact he ▸ (mem_space S).mp hx
  exact (mem_space S).mpr he.le

theorem mem_conjugates_iff : X ∈ conjugates A ↔ (value A).ker ≤ (value X).ker := by
  rw [←space_eq (Submodule.span_eq _),mem_space,Submodule.span_eq]

theorem exists_rows (A : Mat r) :
    ∃ (n : ℕ) (u : Fin n → Row r), n ≤ r*r ∧ Submodule.span ℚ (range u) = (value A).ker := by
  let K := (value A).ker
  let b := Module.finBasis ℚ K
  refine ⟨finrank ℚ K,K.subtype ∘ b,?_,?_⟩
  · simpa [Row] using K.finrank_le
  rw [range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

end
end ZilberPink.Coordinates.GradingLie
