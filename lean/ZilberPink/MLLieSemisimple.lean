import ZilberPink.MLLieAdjoint
import ZilberPink.MLLieOrthogonal
import ZilberPink.NFMonodromy
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Semisimplicity of the complex monodromy Lie algebra

Every abelian ideal is central by the Weil adjoint
identity. The center vanishes by the monodromy splitting.
Cartan's criterion gives the semisimple Lie algebra.
-/

namespace ZilberPink.Coordinates

open Set EndHodge
open scoped ComplexOrder

variable {r : ℕ}

noncomputable def RationalGroup.lieSubalgebra {G : Set (Mat r)} (hG : RationalGroup G) : LieSubalgebra ℂ (Mat r) where
  toSubmodule := lieSpace hG
  lie_mem' hx hy := hG.derivedSpan_le (bracket_mem_derivedSpan hx hy)

theorem isSemisimple_of_adjoint (L : LieSubalgebra ℂ (Mat r)) {H : Mat r} (hp : H.PosDef)
    (ht : ∀ A ∈ L, ∃ T ∈ L, A.conjTranspose * H = H * T)
    (hz : ∀ A ∈ L, (∀ T ∈ L, Commute T A) → A = 0) :
    LieAlgebra.IsSemisimple ℂ L := by
  haveI : LieAlgebra.HasTrivialRadical ℂ L := by
    apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ L).mpr
    intro I hI
    letI := hI
    let J := I.toSubmodule.map L.toSubmodule.subtype
    have hle : J ≤ L.toSubmodule := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hj : ∀ A ∈ L.toSubmodule, ∀ B ∈ J, A * B - B * A ∈ J := by
      rintro A hA _ ⟨b, hb, rfl⟩
      exact ⟨⁅(⟨A, hA⟩ : L), b⁆, I.lie_mem hb, rfl⟩
    have ha : ∀ A ∈ J, ∀ B ∈ J, Commute A B := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have he := trivial_lie_zero I I ⟨a, ha⟩ ⟨b, hb⟩
      exact sub_eq_zero.mp (congrArg (fun t : I => t.val.val) he)
    refine bot_unique fun x hx => (LieSubmodule.mem_bot _).mpr (Subtype.ext ?_)
    have hx' : x.val ∈ J := ⟨x, hx, rfl⟩
    exact hz _ x.property fun _ h => commutes_of_abelian_ideal hp ht hle hj ha h hx'
  infer_instance

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- Holomorphic tangent in the ambient complex matrices,
with their commutator bracket. -/
noncomputable def monodromyLie (z : X) : LieSubalgebra ℂ (Mat r) :=
  (V.rational_algebraicMonodromy z).lieSubalgebra

@[simp] theorem mem_monodromyLie {z : X} {T : Mat r} :
    T ∈ V.monodromyLie z ↔ T ∈ lie (V.algebraicMonodromy z) := Iff.rfl

theorem isSemisimple_monodromyLie [IrreducibleSpace X] (hs : M.Smooth) (z : X) :
    LieAlgebra.IsSemisimple ℂ (V.monodromyLie z) := by
  apply isSemisimple_of_adjoint _ (weil_posDef (V.polarized z z (V.covers z)))
  · exact fun _ h => V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth hs z) h
  intro A ha hc
  exact Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z hs (M.fixedPart hs)) A ha hc

end Variation
end ZilberPink.Coordinates
