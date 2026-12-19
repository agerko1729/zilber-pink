import ZilberPink.AAISlot
import ZilberPink.AAIProduct
import Mathlib.GroupTheory.Index

/-!
# Matrix induction with a distinguished summand

On restriction to the subgroup the identity coset gives
an explicit copy of the original representation.
-/

namespace ZilberPink.Coordinates

open Set Function DirectImage
noncomputable section

variable {G : Type} [Group G] (H : Subgroup G)

structure CosetFrames where
  q : ℕ
  coset : Fin q ≃ (G ⧸ H)
  rep : Fin q → G
  represents : ∀ i, QuotientGroup.mk (rep i) = coset i
  ref : Fin q
  identity : rep ref = 1

theorem exists_cosetFrames [H.FiniteIndex] : Nonempty (CosetFrames H) := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  let e := (Fintype.equivFin (G ⧸ H)).symm
  let k := e.symm (QuotientGroup.mk 1)
  refine ⟨⟨_,e,fun i => if i = k then 1 else (e i).out,?_,k,if_pos rfl⟩⟩
  intro i
  by_cases hi : i = k
  · subst i
    simp only [if_true,k,Equiv.apply_symm_apply]
  simp only [if_neg hi]
  exact Quotient.out_eq _

namespace CosetFrames

variable {H} (F : CosetFrames H)

def perm (g : G) := F.coset.trans ((MulAction.toPerm g⁻¹).trans F.coset.symm)

theorem coset_perm (g : G) (i : Fin F.q) : F.coset (F.perm g i) = g⁻¹ • F.coset i :=
  F.coset.apply_symm_apply _

theorem perm_one : F.perm 1 = Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply F.coset.injective
  rw [F.coset_perm,inv_one,one_smul]
  rfl

theorem perm_mul (g h : G) : F.perm (g*h) = (F.perm g).trans (F.perm h) := by
  apply Equiv.ext
  intro i
  apply F.coset.injective
  simp only [Equiv.trans_apply,F.coset_perm,mul_inv_rev,mul_smul]

def entry (g : G) (i : Fin F.q) : H := by
  refine ⟨(F.rep i)⁻¹ * (g * F.rep (F.perm g i)),QuotientGroup.eq.mp ?_⟩
  change QuotientGroup.mk (F.rep i) = g • (QuotientGroup.mk (F.rep (F.perm g i)) : G ⧸ H)
  rw [F.represents,F.represents,F.coset_perm,smul_inv_smul]

theorem entry_spec (g : G) (i : Fin F.q) : F.rep i * (F.entry g i).val = g * F.rep (F.perm g i) :=
  mul_inv_cancel_left _ _

theorem entry_one (i : Fin F.q) : F.entry 1 i = 1 := by
  apply Subtype.ext
  simp [entry,F.perm_one]

theorem entry_mul (g h : G) (i : Fin F.q) : F.entry (g*h) i = F.entry g i * F.entry h (F.perm g i) := by
  apply Subtype.ext
  change (F.rep i)⁻¹ * (g*h * F.rep (F.perm (g*h) i)) =
    ((F.rep i)⁻¹ * (g * F.rep (F.perm g i))) * ((F.rep (F.perm g i))⁻¹ * (h * F.rep (F.perm h (F.perm g i))))
  rw [F.perm_mul,Equiv.trans_apply]
  group

theorem perm_ref (h : H) : F.perm h.val F.ref = F.ref := by
  apply F.coset.injective
  rw [F.coset_perm,← F.represents,F.identity]
  change QuotientGroup.mk (h.val⁻¹ * 1) = (QuotientGroup.mk 1 : G ⧸ H)
  apply QuotientGroup.eq.mpr
  simpa only [mul_one,inv_inv] using h.property

theorem entry_ref (h : H) : F.entry h.val F.ref = h := by
  apply Subtype.ext
  simp [entry,F.perm_ref,F.identity]

variable {r : ℕ} {K : Type} [CommRing K] (ρ : H →* Block r K)

def induce : G →* Block (F.q*r) K where
  toFun g := blocks (F.perm g) (fun i => ρ (F.entry g i))
  map_one' := by
    simp only [F.perm_one,F.entry_one,map_one]
    exact diag_one
  map_mul' g h := by
    simp only [F.perm_mul,F.entry_mul,map_mul,blocks_mul]

theorem induce_ref (h : H) :
    F.induce ρ h.val * insertAt F.ref = insertAt F.ref * ρ h := by
  have ht := (insert_blocks (F.perm h.val) (fun i => ρ (F.entry h.val i)) F.ref).symm
  rw [F.entry_ref,F.perm_ref] at ht
  exact ht

end CosetFrames
end
end ZilberPink.Coordinates
