import ZilberPink.BBTLevelCoverFinite
import ZilberPink.BBTLevelCoverLocal

/-! The finite change of level is a covering away from stabilizers that identify distinct nearby flags. -/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter Function PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ H : Subgroup (RationalChange r)} (h : Γ ≤ H) (D : Set (polarizedFrames w a Q))

variable (hQ : ∀ e ∈ H, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

variable (hD : Saturated H D) (hI : ∀ e ∈ H, e.integral)

include hQ hD hI in
theorem isCoveringMapOn_reduce (hi : Γ.relIndex H ≠ 0) {S : Set (DomainQuotient H D)}
    (hS : ∀ B : D, project (Γ:=H) B ∈ S → ∀ e ∈ flagStabilizer H B.val,
      e ∈ Γ ∨ ∀ C : D, ∀ p, e.l.mulVec '' step a C.val.val p = step a C.val.val p) :
    IsCoveringMapOn (reduce h D) S := by
  letI := PolarizedQuotient.t2Space (w:=w) (a:=a) Γ (fun e he => hQ e (h he)) (fun e he => hI e (h he))
  have hl : IsLocalHomeomorphOn (reduce h D) (reduce h D ⁻¹' S) := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
    intro x hx
    obtain ⟨B,rfl⟩ := surjective_project x
    obtain ⟨U,hU,hu⟩ := injOn_reduce_of_stabilizer h D hQ hD hI B (hS B hx)
    obtain ⟨W,hw,ho,hB⟩ := mem_nhds_iff.mp hU
    exact ⟨W,ho.mem_nhds hB,Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨(continuous_reduce h D).comp continuous_subtype_val,injOn_iff_injective.mp (hu.mono hw),
        (isOpenMap_reduce h D hQ hD).comp ho.isOpenMap_subtype_val⟩⟩
  refine (isClosedMap_reduce h D hQ hD hi).isCoveringMapOn_of_openPartialHomeomorph
    (fun y _ => finite_fiber_reduce h D hQ hi y) ?_
  intro x hx
  obtain ⟨e,he,hh⟩ := hl x hx
  exact ⟨e,he,hh.symm⟩

end
end ZilberPink.Coordinates.DomainQuotient
