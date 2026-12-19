import ZilberPink.MDTrace
import ZilberPink.MDCentral
import ZilberPink.MDDecomposition

/-!
# Monodromy Lie algebra inside the derived generic Lie algebra

On a smooth irreducible base the generic group is the point
group of a transported polarized splitting. Its integral points
contain a finite-index subgroup of monodromy. On every invariant
complex subspace, the restricted determinant has finite image
on this subgroup. The resulting trace conditions characterize
the derived Lie algebra. No compactness or fixed-part hypothesis
is used here.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B X : Mat r}

theorem pointGroup_mem_derivedSpan_iff (hB : Polarized w a Q B) (hx : X ∈ lie (pointGroup w a B)) :
    X ∈ derivedSpan (pointGroup w a B) ↔ ∀ (s : ℕ) (E : ComplexEmbedding r s),
      (∀ T ∈ pointGroup w a B, E.Preserves T) → (E.l X).trace = 0 := by
  refine ⟨fun h _ E he => E.trace_of_derived he h, fun h => ?_⟩
  obtain ⟨D, hd, hc⟩ := pointGroup_derived_decomposition hB hx
  have hg := rational_pointGroup w a B hB.basis
  have hz : X - D = 0 := by
    apply hg.eq_zero_of_central_trace hB (torus_le_pointGroup w a B) (pointGroup_le_similitudeGroup hB)
      ((lieSpace hg).sub_mem hx (hg.derivedSpan_le hd)) hc
    intro s E he
    rw [map_sub, Matrix.trace_sub, h s E he, E.trace_of_derived he hd, sub_self]
  rwa [sub_eq_zero.mp hz]

theorem lie_matrixClosure_le_derivedSpan (hB : Polarized w a Q B) {Γ : Subgroup (RationalChange r)}
    (hi : (rational_pointGroup w a B hB.basis).integralPoints.relIndex Γ ≠ 0)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    lieSpace (rational_matrixClosure Γ) ≤ derivedSpan (pointGroup w a B) := by
  let hG := rational_pointGroup w a B hB.basis
  let Δ := hG.integralPoints ⊓ Γ
  have hi' : Δ.relIndex Γ ≠ 0 := by rw [show Δ = hG.integralPoints ⊓ Γ from rfl, Subgroup.inf_relIndex_right]; exact hi
  have he : lie (matrixClosure Δ) = lie (matrixClosure Γ) := lie_matrixClosure_eq inf_le_right hi'
  intro X hx
  have hx' : X ∈ lie (matrixClosure Δ) := he.ge hx
  have hg := lie_matrixClosure_subset hG hi (fun _ h => h.1.2) hx
  apply (pointGroup_mem_derivedSpan_iff hB hg).mpr
  intro s E hE
  apply E.trace_of_finite_det Δ _ hx'
  exact E.finite_det hG hB (torus_le_pointGroup _ _ _) hE Δ inf_le_left (fun e h => hQ e h.2)

namespace Variation

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {n : ℕ} {M : ProjectiveModel Y n}
    (V : Variation M r) (hs : M.Smooth) (z : Y)

include hs in
theorem lie_algebraicMonodromy_le_derivedSpan :
    lieSpace (V.rational_algebraicMonodromy z) ≤ derivedSpan (V.genericGroup z) := by
  letI := M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole Y)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have he : V.genericGroup z = pointGroup V.weight V.label B :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  have hB := V.polarized_transportedFrame γ
  have hi := V.integralGenericGroup_relIndex_monodromy hs z
  have he' : V.integralGenericGroup hs z =
      (rational_pointGroup V.weight V.label B hB.basis).integralPoints := by
    ext e
    simp only [V.mem_integralGenericGroup, RationalGroup.mem_integralPoints, he]
  rw [he'] at hi
  rw [he]
  apply lie_matrixClosure_le_derivedSpan hB hi
  rintro _ ⟨p, rfl⟩
  exact V.transportChange_isometry p

end Variation
end ZilberPink.Coordinates
