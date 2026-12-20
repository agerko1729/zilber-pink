import ZilberPink.EllipticDyadicCritical

/-! Deleting finitely many algebraic sites makes a nonconstant rational coordinate unramified. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover
namespace Chart

variable {P : Finset ℂ} (C : Chart P) (R : Finset ℂ)

def branch := C.finite_bad.toFinset.image C.J.val

theorem algebraic_branch (u : ℂ) (hu : u ∈ C.branch) : IsAlgebraic ℚ u := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact C.arithmetic_value (C.algebraic_bad (C.finite_bad.mem_toFinset.mp hz))

def cut := P ∪ C.finite_bad.toFinset ∪ R.biUnion (fun u => (C.finite_level u).toFinset)

theorem mem_cut (z : ℂ) : z ∉ C.cut R ↔ z ∉ P ∧ deriv C.J.val z ≠ 0 ∧ C.J.val z ∉ R := by
  simp only [cut,Finset.mem_union,Finset.mem_biUnion,Set.Finite.mem_toFinset,not_or,bad,level,mem_setOf_eq]
  constructor
  · rintro ⟨⟨h,h'⟩,hh⟩
    exact ⟨h,fun e => h' ⟨h,e⟩,fun u => hh ⟨_,u,h,rfl⟩⟩
  rintro ⟨h,h',hh⟩
  exact ⟨⟨h,fun e => h' e.2⟩,fun ⟨u,hu,_,he⟩ => hh (he.symm ▸ hu)⟩

theorem mem_branch_cut (z : ℂ) : z ∉ C.cut C.branch ↔ z ∉ P ∧ C.J.val z ∉ C.branch := by
  rw [mem_cut]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨hz,he⟩ => ⟨hz,fun e => he
    (Finset.mem_image.mpr ⟨z,C.finite_bad.mem_toFinset.mpr ⟨hz,e⟩,rfl⟩),he⟩⟩

theorem subset_cut : P ⊆ C.cut R := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem algebraic_cut (hR : ∀ t ∈ R, IsAlgebraic ℚ t) (z : ℂ) (hz : z ∈ C.cut R) : IsAlgebraic ℚ z := by
  simp only [cut,Finset.mem_union,Finset.mem_biUnion,Set.Finite.mem_toFinset] at hz
  rcases hz with (h|h)|⟨u,hu,h⟩
  · exact C.sites z h
  · exact C.algebraic_bad h
  exact C.algebraic_level (hR u hu) h

def small : PlaneFunction (C.cut R) R :=
  ⟨C.J.a,C.J.b,fun t ht => C.J.nonzero t ((C.mem_cut R t).mp ht).1,
    fun t ht => ((C.mem_cut R t).mp ht).2.2⟩

theorem algebraic_small : (C.small R).Algebraic := C.algebraic

theorem deriv_small (t : ℂ) (ht : t ∉ C.cut R) : deriv (C.small R).val t ≠ 0 :=
  ((C.mem_cut R t).mp ht).2.1

theorem finite_small (u : punctured R) : ((C.small R).map ⁻¹' {u}).Finite := by
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  refine (C.finite_level u.val).subset ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨((C.mem_cut R t.val).mp t.property).1,congrArg Subtype.val ht⟩

end Chart

end
end ZilberPink.EllipticDyadic
