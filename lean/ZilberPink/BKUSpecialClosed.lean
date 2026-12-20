import ZilberPink.BKUSpecialCounts
import ZilberPink.ArcResolutionDone

/-!
# Algebraicity of a projected real Hodge orbit on a smooth base
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {i x y z : X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    {G : Set (Mat r)} {B : Mat r}

variable (hI : ∀ e ∈ Γ, e.integral) (hG : RationalGroup G)
    (hB : Polarized V.weight V.label (V.Q z) B) (ht : hodgeTorus V.weight V.label B ⊆ G)

omit [IrreducibleSpace X] in
include hQ in
theorem isometry_of_level_path (γ : Path (M.point i) (M.point z)) {e : RationalChange r} (he : e ∈ Γ)
    (u v : Vec r) : pairing (V.Q z) ((e * V.transportChange γ).l.mulVec u)
      ((e * V.transportChange γ).l.mulVec v) = pairing (V.Q i) u v := by
  rw [RationalChange.mul_l, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ e he]
  exact V.transportChange_isometry γ u v

include hQ hI hG hB ht

theorem periodSubdomain_subset_transported : V.periodSubdomain hg G B ⊆ V.transported z G := by
  intro y hy
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point y) (M.point z)
  obtain ⟨e,he,hm⟩ := (V.mem_periodSubdomain_iff hg hQ γ (V.mem_connectedPatch y)).mp hy
  have hq := V.isometry_of_level_path hQ γ he
  exact ⟨y,V.covers y,e * V.transportChange γ,
    RationalChange.integral_comp (hI e he) (V.transportChange_integral γ), hq,
    V.mapsTo_of_subdomain hG hB ht (V.covers y) _ hq hm⟩

/-- Closedness holds for any integral isometry level containing monodromy.
It does not require a proper period map. -/
theorem isClosed_periodSubdomain (hs : M.Smooth) : IsClosed (V.periodSubdomain hg G B) := by
  obtain ⟨D⟩ := Tensor.exists_lineDetector hG
  obtain ⟨K,hK⟩ := exists_nat_ge (pairing (Twist.liftRep D.m D.k V.weight (V.Q z))
    (Twist.proj D.m D.k V.weight D.v) (Twist.proj D.m D.k V.weight D.v)).re
  let W := V.tensorVariation D.m D.k
  let A := V.periodSubdomain hg G B
  have hn (i : X) : M.Near i (fun y => (y ∈ A → i ∈ A) ∧
      (W.classCount K y = W.classCount K i → i ∈ A → y ∈ A)) := by
    letI := M.pathConnected_points
    let γ := PathConnectedSpace.somePath (M.point i) (M.point z)
    have hi := V.mem_connectedPatch i
    refine ((V.open_connectedPatch hs i i hi).and
      (V.near_subdomain_transport hG hB ht D hK hs i)).mono fun y hy => ?_
    have hm (e : RationalChange r) (he : e ∈ Γ) := hy.2 (e * V.transportChange γ)
      (RationalChange.integral_comp (hI e he) (V.transportChange_integral γ))
      (V.isometry_of_level_path hQ γ he)
    dsimp only [A]
    rw [V.mem_periodSubdomain_iff hg hQ γ hi, V.mem_periodSubdomain_iff hg hQ γ hy.1]
    constructor
    · rintro ⟨e,he,h⟩
      exact ⟨e,he,(hm e he).1 h⟩
    · rintro hc ⟨e,he,h⟩
      exact ⟨e,he,(hm e he).2 hc h⟩
  have ha : IsClosed (M.value ⁻¹' A) := isOpen_compl_iff.mp ((M.isOpen_points_iff _).mpr
    fun x hx => (hn x).mono fun _ h hy => hx (h.1 hy))
  exact M.isClosed_of_count_strata (W.isClosed_classCount hs rfl K) ha
    (fun i => (hn i).mono fun _ h he => ⟨h.1,h.2 he⟩)

end
end ZilberPink.Coordinates.Variation
