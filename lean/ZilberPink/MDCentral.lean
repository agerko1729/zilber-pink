import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import ZilberPink.MDComplement

/-!
# Detecting central Lie elements by traces

A nonzero central element acts injectively on an invariant
complement to its kernel. A nonzero eigenvalue there gives
an invariant eigenspace on which the trace is nonzero.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B X : Mat r}

include hG in
theorem eq_zero_of_central_trace (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hQ : G ⊆ similitudeGroup Q) (hx : X ∈ lie G) (hc : ∀ T ∈ G, Commute T X)
    (ht : ∀ (s : ℕ) (E : ComplexEmbedding r s), (∀ T ∈ G, E.Preserves T) → (E.l X).trace = 0) :
    X = 0 := by
  by_contra hn
  let A : Module.End ℂ (Vec r) := X.mulVecLin
  have hcomm (T : Mat r) (h : T ∈ G) (v : Vec r) : A (T.mulVec v) = T.mulVec (A v) := by
    change X.mulVec (T.mulVec v) = T.mulVec (X.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hc T h).eq]
  have hk (T : Mat r) (h : T ∈ G) : MapsTo T.mulVec A.ker A.ker := by
    intro v hv
    change A (T.mulVec v) = 0
    rw [hcomm T h, show A v = 0 from hv, Matrix.mulVec_zero]
  obtain ⟨W, hd, he, hw⟩ := hG.exists_invariant_complement hB hT hQ A.ker hk
  have hW : W ≠ ⊥ := by
    intro hz
    rw [hz, sup_bot_eq] at he
    apply hn
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [Matrix.zero_mulVec]
    exact show v ∈ A.ker from he.ge Submodule.mem_top
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  have hy : ∀ v ∈ W, A v ∈ W := by
    obtain ⟨E, hE⟩ := ComplexEmbedding.exists_space W
    have hp := E.preserves_lie (fun T h => E.preserves_iff.mpr (by rw [hE]; exact hw T h)) hx
    have hm := E.preserves_iff.mp hp
    rw [hE] at hm
    exact hm
  let L : Module.End ℂ W := A.restrict hy
  obtain ⟨c, hc'⟩ := L.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  have hv' : v.val ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have heq : A v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hn' : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at heq
    exact hv' (Submodule.disjoint_def.mp hd _ heq v.property)
  let U := A.eigenspace c
  have hvU : v.val ∈ U := Module.End.mem_eigenspace_iff.mpr heq
  have hu : Module.finrank ℂ U ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero.mp h] at hvU
    exact hv' hvU
  obtain ⟨E, hE⟩ := ComplexEmbedding.exists_space U
  have hp (T : Mat r) (h : T ∈ G) : E.Preserves T := by
    rw [E.preserves_iff, hE]
    intro u hm
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hcomm T h, Module.End.mem_eigenspace_iff.mp hm, Matrix.mulVec_smul]
  have hl : E.l X = c • 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    have h : X.mulVec (E.A.mulVec u) = c • E.A.mulVec u :=
      Module.End.mem_eigenspace_iff.mp (hE.le (E.mem_space u))
    rw [E.l_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, E.leftInverse u,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hh := ht _ E hp
  rw [hl, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hh
  exact mul_ne_zero hn' (Nat.cast_ne_zero.mpr hu) hh

end ZilberPink.Coordinates.RationalGroup
