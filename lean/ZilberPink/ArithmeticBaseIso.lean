import ZilberPink.ArithmeticBaseCode

/-!
# A countable family of stable bases up to regular isomorphism
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ArithmeticBase

variable {C : Code} {A B : ModelObj}

theorem Presentation.iso (P : Presentation C A) (Q : Presentation C B) : Nonempty (A.RegularIso B) := by
  have he : range P.f = range Q.f := P.image.trans Q.image.symm
  have hx (x) : ∃ y, Q.f y = P.f x := he.le (mem_range_self x)
  choose g hg using hx
  have hi : Injective g := fun x y h => P.injective ((hg x).symm.trans ((congrArg Q.f h).trans (hg y)))
  have hs : Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := he.ge (mem_range_self y)
    exact ⟨x,Q.injective ((hg x).trans hx)⟩
  let e := Equiv.ofBijective g ⟨hi,hs⟩
  have ht : Q.f ∘ e = P.f := funext hg
  have hu : P.f ∘ e.symm = Q.f := by
    funext y
    rw [← ht]
    exact congrArg Q.f (e.apply_symm_apply y)
  exact ⟨⟨e,Q.detects _ _ (ht.symm ▸ P.regular),P.detects _ _ (hu.symm ▸ Q.regular)⟩⟩

def Index := {C : Code // ∃ B : ModelObj, B.M.StableOverAlgebraics ∧ Nonempty (Presentation C B)}

instance : Countable Index := by
  letI := countable
  unfold Index
  infer_instance

def obj (i : Index) := i.property.choose

theorem stable (i : Index) : (obj i).M.StableOverAlgebraics := i.property.choose_spec.1

/-- No enumeration algorithm is claimed. Both closed sets in each
locally closed image have equations over the algebraic numbers. -/
theorem exists_iso (B : ModelObj) (hB : B.M.StableOverAlgebraics) :
    ∃ i, Nonempty (B.RegularIso (obj i)) := by
  obtain ⟨C,⟨P⟩⟩ := exists_code B hB
  let i : Index := ⟨C,B,hB,⟨P⟩⟩
  obtain ⟨Q⟩ := i.property.choose_spec.2
  exact ⟨i,P.iso Q⟩

end ArithmeticBase
end
end ZilberPink.Coordinates
