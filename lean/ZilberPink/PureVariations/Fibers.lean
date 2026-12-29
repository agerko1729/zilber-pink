import ZilberPink.PureVariations.Lattices
import ZilberPink.PureVariations.Opposed

/-!
# Hodge structures on complexified stalks

The opposition and polarization conditions on a marked fiber follow
from the corresponding basis-free conditions and conversely.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {B : TopCat.{0}} {S : B.Presheaf AddCommGrpCat.{0}} {U : Opens B} {x : B} {r : ℕ}

theorem bar_smul (z : ℂ) (v : ComplexStalk S x) :
    bar S x (z • v) = star z • bar S x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | tmul c u =>
    rw [TensorProduct.smul_tmul']
    change (star (z * c)) ⊗ₜ[ℤ] u = star z • ((star c) ⊗ₜ[ℤ] u)
    rw [TensorProduct.smul_tmul', smul_eq_mul, star_mul']

def barSpace (A : Submodule ℂ (ComplexStalk S x)) : Submodule ℂ (ComplexStalk S x) where
  carrier := {v | bar S x v ∈ A}
  zero_mem' := by simp
  add_mem' := fun hv hu => by rw [mem_setOf_eq, map_add]; exact A.add_mem hv hu
  smul_mem' := fun z v hv => by rw [mem_setOf_eq, bar_smul]; exact A.smul_mem _ hv

/-- A pure polarized Hodge structure on a fiber, with the weight-dependent
sign absorbed in the polarizing form. -/
structure Polarizes (w : ℤ) (F : ℤ → Submodule ℂ (ComplexStalk S x))
    (b : LinearMap.BilinForm ℂ (ComplexStalk S x)) : Prop where
  antitone : Antitone F
  exhaustive : ∃ p, F p = ⊤
  separated : ∃ p, F p = ⊥
  complementary : ∀ p, IsCompl (F p) (barSpace (F (w + 1 - p)))
  nondegenerate : b.SeparatingLeft
  parity : ∀ v u, b v u = (-1 : ℂ) ^ w * b u v
  isotropic : ∀ p v u, v ∈ F p → u ∈ F (w + 1 - p) → b v u = 0
  positive : ∀ p v, v ∈ F p → bar S x v ∈ F (w - p) → v ≠ 0 →
    0 < (Complex.I ^ (2 * p - w) * b v (bar S x v)).re

def spaces (P : Marking S r U) (h : x ∈ U) :
    Submodule ℂ (ComplexStalk S x) ≃o Submodule ℂ (Vec r) :=
  Submodule.orderIsoMapComap (P.complexCoordinates h)

variable (P : Marking S r U) (h : x ∈ U)

theorem spaces_set (A : Submodule ℂ (ComplexStalk S x)) :
    (spaces P h A : Set (Vec r)) = P.complexCoordinates h '' (A : Set _) := rfl

theorem mem_spaces (A : Submodule ℂ (ComplexStalk S x)) (v : ComplexStalk S x) :
    P.complexCoordinates h v ∈ spaces P h A ↔ v ∈ A :=
  (P.complexCoordinates h).injective.mem_set_image

theorem spaces_bar (A : Submodule ℂ (ComplexStalk S x)) :
    spaces P h (barSpace A) = conjugate (spaces P h A) := by
  ext u
  obtain ⟨v, rfl⟩ := (P.complexCoordinates h).surjective u
  change _ ↔ star (P.complexCoordinates h v) ∈ spaces P h A
  rw [← coords_bar, mem_spaces, mem_spaces]
  rfl

private theorem matrixForm_parity (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    (∀ v u, matrixForm Q v u = (-1 : ℂ) ^ w * matrixForm Q u v) ↔
    (∀ i j, Q i j = (-1 : ℚ) ^ w * Q j i) := by
  constructor
  · intro h' i j
    have hh := h' (Pi.single i 1) (Pi.single j 1)
    simp only [matrixForm_single] at hh
    apply (Rat.cast_injective (α := ℂ))
    push_cast
    exact hh
  intro hp v u
  rw [matrixForm_apply, matrixForm_apply]
  unfold pairing
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hp j i]
  push_cast
  ac_rfl

variable {Q : Matrix (Fin r) (Fin r) ℚ} {b : Forms S} (hb : Represents b P h Q)
    (F : ℤ → Submodule ℂ (ComplexStalk S x)) (w : ℤ)

include hb in
theorem polarizes_iff : Polarizes w F (b x) ↔ IsPolarized w (fun p => spaces P h (F p)) Q := by
  let e := P.complexCoordinates h
  let o := spaces P h
  have ha v u : pairing Q (e v) (e u) = b x v u := by rw [← matrixForm_apply]; exact hb v u
  have hc v : star (e v) = e (bar S x v) := (coords_bar P h v).symm
  have hm p v : e v ∈ o (F p) ↔ v ∈ F p := mem_spaces P h (F p) v
  have hco p : IsCompl (F p) (barSpace (F (w + 1 - p))) ↔
      IsCompl (o (F p)) (conjugate (o (F (w + 1 - p)))) := by
    rw [o.isCompl_iff, show o (barSpace _) = _ from spaces_bar P h _]
  have hd : (b x).SeparatingLeft ↔ Q.det ≠ 0 := by
    rw [← matrixForm_separatingLeft]
    constructor
    · intro h₁ v hv
      obtain ⟨v, rfl⟩ := e.surjective v
      exact e.map_eq_zero_iff.mpr (h₁ v fun u => (hb v u).symm.trans (hv (e u)))
    intro h₁ v hv
    apply e.map_eq_zero_iff.mp
    apply h₁
    intro u
    obtain ⟨u, rfl⟩ := e.surjective u
    exact (hb v u).trans (hv u)
  have hp : (∀ v u, b x v u = (-1 : ℂ) ^ w * b x u v) ↔
      (∀ i j, Q i j = (-1 : ℚ) ^ w * Q j i) := by
    rw [← matrixForm_parity]
    constructor
    · intro h₁ v u
      obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨u, rfl⟩ := e.surjective u
      rw [matrixForm_apply, matrixForm_apply, ha, ha, h₁]
    intro h₁ v u
    rw [← hb v u, ← hb u v, h₁]
  constructor
  · intro k
    obtain ⟨p, hp'⟩ := k.exhaustive
    obtain ⟨q, hq⟩ := k.separated
    refine ⟨⟨fun _ _ ha' => o.monotone (k.antitone ha'), ⟨p, ?_⟩, ⟨q, ?_⟩,
      fun i => (hco i).mp (k.complementary i)⟩, hd.mp k.nondegenerate, hp.mp k.parity, ?_, ?_⟩
    · exact (congrArg o hp').trans o.map_top
    · exact (congrArg o hq).trans o.map_bot
    · intro i v u hv hu
      obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨u, rfl⟩ := e.surjective u
      rw [ha]
      exact k.isotropic i v u ((hm _ _).mp hv) ((hm _ _).mp hu)
    intro i v hv hv' hn
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [hc] at hv' ⊢
    rw [ha]
    exact k.positive i v ((hm _ _).mp hv) ((hm _ _).mp hv') (e.map_eq_zero_iff.not.mp hn)
  intro k
  obtain ⟨p, hp'⟩ := k.opposed.exhaustive
  obtain ⟨q, hq⟩ := k.opposed.separated
  refine ⟨fun _ _ ha' => o.le_iff_le.mp (k.opposed.antitone ha'),
    ⟨p, o.injective (hp'.trans o.map_top.symm)⟩, ⟨q, o.injective (hq.trans o.map_bot.symm)⟩,
    fun i => (hco i).mpr (k.opposed.complementary i), hd.mpr k.nondegenerate, hp.mpr k.parity, ?_, ?_⟩
  · intro i v u hv hu
    rw [← ha]
    exact k.isotropic i (e v) (e u) ((hm _ _).mpr hv) ((hm _ _).mpr hu)
  intro i v hv hv' hn
  rw [← ha, ← hc]
  apply k.positive i (e v) ((hm _ _).mpr hv) _ (e.map_eq_zero_iff.not.mpr hn)
  rw [hc]
  exact (hm _ _).mpr hv'

end
end ZilberPink.Coordinates.PureVariations
