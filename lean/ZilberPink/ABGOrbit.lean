import Mathlib.RingTheory.LocalRing.Module
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dyadic lattice spanned by translates of an evaluation row

Following OpenAI, *Effective Zilber–Pink for mixed Shimura
varieties*, in “Bounds for the mean jet order”, take the dual
of the span of the rows. Full rank requires the explicit
zero-annihilator condition on the original lattice.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

structure Action (Γ E : Type) [Group Γ] [AddCommGroup E] [Module R E] where
  ρ : Γ →* (E ≃ₗ[R] E)
  e : Dual R E

namespace Action

variable (A : Action Γ E)

def row (g : Γ) : Dual R E := A.e.comp (A.ρ g).toLinearMap

def rows : Submodule R (Dual R E) := Submodule.span R (Set.range A.row)

theorem row_mem (g : Γ) : A.row g ∈ A.rows := Submodule.subset_span ⟨g,rfl⟩

def translated (g : Γ) : A.rows := ⟨A.row g,A.row_mem g⟩

theorem span_translated : Submodule.span R (Set.range A.translated) = ⊤ :=
  (A.rows.span_range_subtype_eq_top_iff A.row_mem).mpr rfl

abbrev Enlargement := Dual R A.rows

def embedding : E →ₗ[R] A.Enlargement := A.rows.subtype.dualMap.comp (Dual.eval R E)

@[simp] theorem embedding_apply (v : E) (l : A.rows) : A.embedding v l = l.val v := rfl

/-- An arithmetic density argument must supply this property
when applying the construction to a quotient of polynomials. -/
def Separates : Prop := ∀ v, (∀ g, A.e (A.ρ g v) = 0) → v = 0

theorem embedding_injective (h : A.Separates) : Function.Injective A.embedding := by
  apply LinearMap.ker_eq_bot.mp
  refine bot_unique fun v hv => h v fun g => ?_
  exact DFunLike.congr_fun (show A.embedding v = 0 from hv) (A.translated g)

variable [Module.Free R E] [Module.Finite R E]

instance rows_free : Module.Free R A.rows :=
  Module.Free.of_basis (Submodule.basisOfPid (finBasis R E).dualBasis A.rows).2

theorem rows_finrank (h : A.Separates) : finrank R A.rows = finrank R E := by
  have he := (finBasis R E).toDualEquiv.finrank_eq
  have hr := (finBasis R A.rows).toDualEquiv.finrank_eq
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective A.rows.subtype_injective).trans_eq he.symm)
    ((LinearMap.finrank_le_finrank_of_injective (A.embedding_injective h)).trans_eq hr.symm)

structure Translates where
  g : Fin (finrank R E) → Γ
  basis : Basis (Fin (finrank R E)) R A.rows
  eq_row : ∀ i, basis i = A.translated (g i)

/-- Apply the local-ring basis theorem to the row lattice itself.
Its proof uses the residue field and Nakayama's lemma. -/
theorem exists_translates (h : A.Separates) : Nonempty A.Translates := by
  classical
  letI := Module.finitePresentation_of_finite R A.rows
  obtain ⟨κ,g,b,he⟩ := Module.exists_basis_of_span_of_flat A.translated A.span_translated
  let f := (b.indexEquiv (finBasis R A.rows)).trans (finCongr (A.rows_finrank h))
  exact ⟨⟨g ∘ f.symm,b.reindex f,fun i => by rw [Basis.reindex_apply,he]; rfl⟩⟩

end Action

end
end ZilberPink.DyadicOrbit
