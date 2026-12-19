import ZilberPink.ABQOperator
import ZilberPink.ABQLevel

/-!
# Clearing the row lattice of a finite-index subgroup

The exponent lost on each row is logarithmic in the
group index. The fixed initial exponent comes from
the congruence subgroup.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def FiniteSeparates : Prop := ∀ H : Subgroup Γ, H.index ≠ 0 → (A.restrict H).Separates

variable [Module.Free R E] [Module.Finite R E]

theorem clear_row (H : Subgroup Γ) (hi : H.index ≠ 0) {g : Γ} (hg : A.Congruent g) :
    (2:R)^((Nat.log 2 H.index + 2)*finrank R E) • A.row g ∈ (A.restrict H).rows := by
  obtain ⟨m,hm,hm',hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi g
  obtain ⟨T,hT⟩ := hg
  let C := Algebra.adjoin R {A.operators g ^ m}
  let L : Module.End R E →ₗ[R] Dual R E := LinearMap.compRight R A.e
  have hh : C.toSubmodule ≤ (A.restrict H).rows.comap L := by
    apply adjoin_le_of_pow
    intro k
    rw [← map_pow,← map_pow]
    exact (A.restrict H).row_mem ⟨_,H.pow_mem hmem k⟩
  have h := hh (clear_operator C hT hm hm' (Algebra.subset_adjoin rfl))
  change L (_ • A.operators g) ∈ (A.restrict H).rows at h
  rw [map_smul] at h
  exact h

theorem clearing_of_congruence {C : Subgroup Γ} (hc : ∀ g ∈ C, A.Congruent g)
    {t : ℕ} (ht : multiples (Dual R E) t ≤ (A.restrict C).rows) (H : Subgroup Γ) (hi : H.index ≠ 0) :
    multiples (Dual R E) (((Nat.log 2 H.index + 2)*finrank R E)+t) ≤ (A.restrict H).rows := by
  let d := (Nat.log 2 H.index + 2)*finrank R E
  let L := ((2:R)^d • LinearMap.id : Dual R E →ₗ[R] Dual R E)
  have hh : (A.restrict C).rows ≤ (A.restrict H).rows.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact A.clear_row H hi (hc _ g.property)
  rintro _ ⟨x,rfl⟩
  change (2:R)^(d+t) • x ∈ (A.restrict H).rows
  rw [pow_add,mul_smul]
  exact hh (ht ⟨x,rfl⟩)

theorem uniform_clearing (h : A.FiniteSeparates) :
    ∃ t : ℕ, ∀ H : Subgroup Γ, H.index ≠ 0 →
      multiples (Dual R E) ((Nat.log 2 H.index + 2)*finrank R E+t) ≤ (A.restrict H).rows := by
  have hs : A.Separates := fun v hv => h ⊤ (by simp) v (fun g => hv g.val)
  obtain ⟨C,hi,hc⟩ := A.exists_congruence hs
  obtain ⟨t,_,_,ht,_⟩ := (A.restrict C).exists_index (h C hi)
  exact ⟨t,A.clearing_of_congruence hc ht⟩

end Action

end
end ZilberPink.DyadicOrbit
