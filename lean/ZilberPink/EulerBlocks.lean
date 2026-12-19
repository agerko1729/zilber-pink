import ZilberPink.EulerBracket
import ZilberPink.TransvectionLie

/-!
# The two traceless blocks in a reference marking
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open HodgeSum EndHodge Transvection

variable {r s : ℕ}

private theorem traceless_conj {T X : Mat r} (hd : T.det ≠ 0) (h : X ∈ traceless r) :
    T * X * T⁻¹ ∈ traceless r := by
  change (T * X * T⁻¹).trace = 0
  rw [Matrix.trace_mul_comm,← mul_assoc,T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd),one_mul]
  exact h

theorem preserves_traceBlocks {T : Mat r} {S : Mat s} (hT : T.det ≠ 0) (hS : S.det ≠ 0) :
    MapsTo (action (block T S)).mulVec (subspace (traceBlocks r s)) (subspace (traceBlocks r s)) := by
  intro v hv
  change unpack v ∈ traceBlocks r s at hv
  obtain ⟨⟨X,Y⟩,he⟩ := hv
  change block X.val Y.val = unpack v at he
  change unpack ((action (block T S)).mulVec v) ∈ traceBlocks r s
  rw [action,unpack_mulVec,← he,block_inv hT hS,block_mul,block_mul,mem_traceBlocks]
  exact ⟨traceless_conj hT X.property,traceless_conj hS Y.property⟩

namespace Realization

variable {P : Finset ℂ} {V : Variation (model P) r} {W : Variation (model P) s}
    {A : ℂ → Mat r} {B : ℂ → Mat s}
    (C : Realization V A) (D : Realization W B) (hw : V.weight = W.weight)
    (hs : (model P).Smooth) (z : Space P)

theorem directSum_based (x : Space P) (t : ℂ) :
    ((C.directSum D hw).based hs z).C x t = block ((C.based hs z).C x t) ((D.based hs z).C x t) := by
  let U := V.directSum W hw
  have he : (U.referenceTransport z x).v = block (V.referenceTransport z x).v (W.referenceTransport z x).v := by
    rw [← Matrix.inv_eq_right_inv (U.referenceTransport z x).lv,V.directSum_referenceTransport,
      block_inv (V.referenceTransport z x).det_left_ne_zero (W.referenceTransport z x).det_left_ne_zero,
      Matrix.inv_eq_right_inv (V.referenceTransport z x).lv,Matrix.inv_eq_right_inv (W.referenceTransport z x).lv]
  change block _ _ * (U.referenceTransport z x).v = _
  rw [he,block_mul]
  rfl

end Realization

theorem Realization.independent_preserves {P : Finset ℂ} {V W : Variation (model P) 2}
    {A B : ℂ → Mat 2} (C : Realization V A) (D : Realization W B) (hw : V.weight = W.weight)
    {hs : (model P).Smooth} {x y z : Space P}
    (hx : V.HasUnipotentLoop W x) (hy : W.HasUnipotentLoop V y) (R : (V.directSum W hw).MonodromySplit hs z) :
    ((C.directSum D hw).based hs z).endomorphisms.Preserves R.E := by
  intro u
  change MapsTo (action (((C.directSum D hw).based hs z).C u (coord u))).mulVec _ _
  rw [C.directSum_based D hw hs z,R.monodromy,Variation.monodromySpace,lieSubspace,
    V.independent_unipotent_lie W hw hs hx hy z]
  exact preserves_traceBlocks ((C.based hs z).det u) ((D.based hs z).det u)

end
end ZilberPink.Fuchsian
