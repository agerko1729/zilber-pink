import Mathlib.LinearAlgebra.Trace
import ZilberPink.AOStabilizer

/-!
# Restricting the overgroup

The geometric subgroup in an intermediate group has the
same image. On the character stabilizer the conjugation
test holds without a choice of representatives.
-/

namespace ZilberPink.Arithmetic

open Set

variable {Γ K : Type*} [Group Γ] {N : Subgroup Γ} [Field K] {r : ℕ} (σ : N →* Square K r)
    (H : Subgroup Γ)

def insideMap : N.subgroupOf H →* N where
  toFun n := ⟨n.val.val, n.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def insideRep : N.subgroupOf H →* Square K r := σ.comp (insideMap H)

theorem insideRep_range (h : N ≤ H) : range (insideRep σ H) = range σ := by
  ext A
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨insideMap H n, rfl⟩
  rintro ⟨n, rfl⟩
  exact ⟨⟨⟨n, h n.property⟩, n.property⟩, rfl⟩

theorem insideRep_continuous [TopologicalSpace Γ] [TopologicalSpace K] (h : Continuous σ) :
    Continuous (insideRep σ H) :=
  h.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

variable [N.Normal]

theorem insideRep_invariant (hh : H ≤ traceStabilizer (matrixTrace σ)) (g : H) (a : N.subgroupOf H) :
    (insideRep σ H (conj (N.subgroupOf H) g a)).trace = (insideRep σ H a).trace :=
  mem_traceStabilizer.mp (hh g.property) (insideMap H a)

theorem insideRep_stable (h : N ≤ H) (F : H →* Module.End K (Fin r → K))
    (hr : ∀ a : N.subgroupOf H, F (a : H) = (insideRep σ H a).mulVecLin) :
    H ≤ traceStabilizer (matrixTrace σ) := by
  intro g hg
  apply mem_traceStabilizer.mpr
  let u : H := ⟨g, hg⟩
  intro n
  let a : N.subgroupOf H := ⟨⟨n, h n.property⟩, n.property⟩
  have htr (b : N.subgroupOf H) :
      (insideRep σ H b).trace = LinearMap.trace K (Fin r → K) (F (b : H)) := by
    rw [hr]
    exact (Matrix.trace_toLin'_eq _).symm
  change (insideRep σ H (conj (N.subgroupOf H) u a)).trace = (insideRep σ H a).trace
  rw [htr, htr]
  change LinearMap.trace K (Fin r → K) (F (u * a.val * u⁻¹)) = _
  rw [map_mul F, map_mul F, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul F, inv_mul_cancel, map_one F, one_mul]

end ZilberPink.Arithmetic
