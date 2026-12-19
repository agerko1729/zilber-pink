import ZilberPink.AOStabilizer
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Stabilization of the ideals of a semisimple Lie algebra

There are finitely many ideals. An action by bracket
automorphisms fixes each ideal on a finite-index normal
subgroup. This does not assert that its action is inner.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K Γ L : Type*} [Field K] [Group Γ] [LieRing L] [LieAlgebra K L]

theorem finite_lie_ideals [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    Finite (LieIdeal K L) := by
  let S := {I : LieIdeal K L | IsAtom I}
  have hf : S.Finite := WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom
  apply finite_univ_iff.mp
  refine (hf.powerset.image sSup).subset fun I _ => ?_
  have ht : I ≤ sSup S := by rw [show sSup S = ⊤ from LieAlgebra.IsSemisimple.sSup_atoms_eq_top]; exact le_top
  obtain ⟨T, hT, he⟩ := (LieAlgebra.IsSemisimple.booleanGenerators K L).atomistic I ht
  exact ⟨T, hT, he.symm⟩

variable (ρ : Representation K Γ L)
    (h : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆)

private def idealHom (g : Γ) : L →ₗ⁅K⁆ L where
  toLinearMap := ρ g
  map_lie' := h g _ _

private abbrev idealAction : MulAction Γ (LieIdeal K L) where
  smul g I := I.comap (idealHom ρ h g⁻¹)
  one_smul I := by
    ext x
    change ρ (1 : Γ)⁻¹ x ∈ I ↔ x ∈ I
    rw [inv_one, map_one]
    rfl
  mul_smul g t I := by
    ext x
    change ρ (g * t)⁻¹ x ∈ I ↔ ρ t⁻¹ (ρ g⁻¹ x) ∈ I
    rw [mul_inv_rev, map_mul]
    rfl

def idealPermutation : Γ →* Equiv.Perm (LieIdeal K L) :=
  letI := idealAction ρ h
  MulAction.toPermHom Γ (LieIdeal K L)

theorem mem_idealPermutation_ker {g : Γ} :
    g ∈ (idealPermutation ρ h).ker ↔ ∀ (I : LieIdeal K L) x, ρ g x ∈ I ↔ x ∈ I := by
  rw [← Subgroup.inv_mem_iff, MonoidHom.mem_ker]
  constructor
  · intro he I x
    have he' := DFunLike.congr_fun he I
    change I.comap (idealHom ρ h g⁻¹⁻¹) = I at he'
    rw [inv_inv] at he'
    change x ∈ I.comap (idealHom ρ h g) ↔ _
    rw [he']
  · intro he
    refine Equiv.ext fun I => ?_
    ext x
    change ρ g⁻¹⁻¹ x ∈ I ↔ x ∈ I
    rw [inv_inv]
    exact he I x

theorem finiteIndex_idealPermutation [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    (idealPermutation ρ h).ker.FiniteIndex := by
  haveI : Finite (LieIdeal K L) := finite_lie_ideals
  infer_instance

theorem isOpen_idealPermutation [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace L]
    (hc : ∀ x, Continuous (fun g => ρ g x)) (hi : ∀ I : LieIdeal K L, IsClosed (I : Set L)) :
    IsOpen ((idealPermutation ρ h).ker : Set Γ) := by
  haveI := finiteIndex_idealPermutation ρ h
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  let S := {g | ∀ (I : LieIdeal K L) (x : I), ρ g x.val ∈ I}
  have hs : IsClosed S := by
    simp only [S, setOf_forall]
    exact isClosed_iInter fun I => isClosed_iInter fun x => (hi I).preimage (hc x.val)
  have he : ((idealPermutation ρ h).ker : Set Γ) = S ∩ Inv.inv ⁻¹' S := by
    ext g
    constructor
    · intro hg
      exact ⟨fun I x => ((mem_idealPermutation_ker ρ h).mp hg I _).mpr x.property,
        fun I x => ((mem_idealPermutation_ker ρ h).mp ((idealPermutation ρ h).ker.inv_mem hg) I _).mpr x.property⟩
    rintro ⟨hu, hv⟩
    refine (mem_idealPermutation_ker ρ h).mpr fun I x => ⟨fun hx => ?_, fun hx => hu I ⟨x,hx⟩⟩
    have hh : ρ g⁻¹ (ρ g x) ∈ I := hv I ⟨ρ g x, hx⟩
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at hh
    exact hh
  rw [he]
  exact hs.inter (hs.preimage continuous_inv)

end ZilberPink.Arithmetic
