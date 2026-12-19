import ZilberPink.BelyiModel

/-!
# Adding finitely many punctures
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Polynomial Belyi
noncomputable section

variable {P Q : Finset ℂ} (h : P ⊆ Q)

def inclusion (x : Space Q) : Space P :=
  of (coord x) (fun he => coord_notMem x (h he))

theorem inclusion_regular : (model Q).RegularInCharts (model P) (inclusion h) := by
  intro x
  refine ⟨univ,0,0,![1,MvPolynomial.X 1],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨by simp,one_ne_zero,fun j => ?_⟩
  fin_cases j <;> simp [inclusion]

theorem inclusion_injective : Injective (inclusion h) :=
  fun _ _ he => coord_injective (congrArg (coord (F := P)) he)

theorem inclusion_cofinite : (range (inclusion h))ᶜ.Finite := by
  apply (Q.finite_toSet.preimage (coord_injective (F := P)).injOn).subset
  intro x hx
  by_contra hn
  exact hx ⟨of (coord x) hn,coord_injective rfl⟩

end
end ZilberPink.Coordinates.AffineLine
