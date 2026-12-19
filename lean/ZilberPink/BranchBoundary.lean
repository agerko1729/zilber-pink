import ZilberPink.BranchFill
import ZilberPink.CuspSymmetryZeros

/-! # Generic Jacobian orders for a period map with an exact crossing boundary -/

namespace ZilberPink.Coordinates.Variation

open Filter Set ProjectiveModel DomainQuotient ComplexGerms JointCusp DomainQuotient.BranchMap
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r p : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {D : Set (polarizedFrames V.weight V.label (V.Q z))} [LocallyCompactSpace (DomainQuotient Γ D)]
    (hD : LocallySaturated Γ D)
    (hm : ∀ t : (M.restrictOpen ho).Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    (hp : p = (V.data.p (whole U)).toNat)

omit [IrreducibleSpace X] in
include hQ hI in
theorem selections_of_exactCrossing (hb : M.ExactCrossing U) :
    ∀ x ∉ U, ∃ (A : M.CuspChart U x) (P : V.PowerCusp (openValue U ∘ A.g))
      (η : Path ((M.restrictOpen ho).point P.center) ((M.restrictOpen ho).point z)), P.SelectionEquations η Γ := by
  intro x hx
  obtain ⟨A⟩ := hb.chart hx
  obtain ⟨P⟩ := V.powerCusp_chart A
  letI := (M.restrictOpen ho).pathConnected_points
  let η := PathConnectedSpace.somePath ((M.restrictOpen ho).point P.center) ((M.restrictOpen ho).point z)
  refine ⟨A,P,η,fun c T ht => ?_⟩
  have h : P.localGroup η Γ ≤ PeriodSymmetry.isometries (V.Q P.center) := P.local_isometry η hQ
  have hu := P.symmetry_zeros A.positive h (P.local_integral η hI) (test := T) ht
  simpa only [PowerCusp.Select,PowerCusp.Matches,CuspSymmetry.Good,PeriodSymmetry.Fixes,CuspSymmetry.untwist,and_assoc] using hu

theorem isClosed_orderThreshold_of_exactCrossing (ht : M.Smooth) (hk : M.ClassicallyCompact)
    (hb : M.ExactCrossing U) (c j : ℕ) :
    IsClosed {y | threshold c (V.periodStabilizerCount hΓ y) ((V.domainBranch hs hΓ hQ hI hD hm hp).OrderAtLeast j y)} :=
  V.isClosed_orderThreshold_of_selections hs hΓ hQ hI hD hm hp ht hk (V.selections_of_exactCrossing hQ hI hb) c j

theorem genericOrders_of_exactCrossing (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : M.ExactCrossing U) :
    (V.domainBranch hs hΓ hQ hI hD hm hp).GenericOrders :=
  V.genericOrders_of_selections hs hΓ hQ hI hD hm hp ht hk (V.selections_of_exactCrossing hQ hI hb)

end
end ZilberPink.Coordinates.Variation
