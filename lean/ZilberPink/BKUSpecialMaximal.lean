import ZilberPink.BKUSpecialCounts
import ZilberPink.ArcResolutionDone
import ZilberPink.SmoothImage
import ZilberPink.SmoothSpecial

/-!
# Special components of period preimages

Only the ambient base is assumed smooth. To extend membership from a
generic point to its possibly singular subvariety, use a regular sheet
accumulating at that point and Zariski closedness.
-/

/-!
## Algebraicity of a projected real Hodge orbit on a smooth base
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

/-! ## Maximal components -/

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
    (hs : M.Smooth) {Y : Subvariety X}

include hQ hI hG hB ht hs in
theorem subset_periodSubdomain_of_generic (hx : V.GenericByPaths Y x) (ha : x ∈ V.periodSubdomain hg G B) :
    (Y : Set X) ⊆ V.periodSubdomain hg G B := by
  let A := V.periodSubdomain hg G B
  have hA := V.isClosed_periodSubdomain hg hQ hI hG hB ht hs
  obtain ⟨hx,hm⟩ := (V.genericByPaths_iff_smooth hs).mp hx
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  have hi := V.mem_connectedPatch x
  obtain ⟨e,he,ho⟩ := (V.mem_periodSubdomain_iff hg hQ γ hi).mp ha
  let f := e * V.transportChange γ
  have hf := V.mapsTo_of_subdomain hG hB ht (V.covers x) f (V.isometry_of_level_path hQ γ he) ho
  have hn : M.Near x (fun y => V.markedGroup x y ⊆ V.markedGroup x x → y ∈ A) :=
    ((V.open_connectedPatch hs x x hi).and (V.near_real_orbit_of_subset hs (V.covers x)
      (V.markedGroup_rational (V.covers x)) Subset.rfl)).mono fun y hy hh =>
        (V.mem_periodSubdomain_iff hg hQ γ hy.1).mpr
          ⟨e,he,hG.mem_real_orbit_trans (f.mem_real_orbit_mul hf (hy.2 hh)) ho⟩
  by_contra h
  obtain ⟨E,hE,hp,hreg⟩ := M.generic_immersedPlot Y
  have hh : ¬ (Y : Set X) ⊆ E ∪ A := fun hsub =>
    (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 E A hE hA hsub).elim hp h
  obtain ⟨y,_,hy,hg',_,_,hle,_,hcl⟩ := V.regular_control_max hs hx (V.covers x) (hE.union hA) hh
    (fun u hu hne => hreg u hu (fun he => hne (Or.inl he)))
  have hself : (1 : RationalChange r).act '' V.markedGroup x x = V.markedGroup x x := by
    have ha : (1 : RationalChange r).act = id := by
      funext T
      change 1 * T * 1 = T
      rw [one_mul,mul_one]
    rw [ha,image_id]
  have heq := (V.image_eq_iff_label_eq (V.covers x) hy hm hg' 1 (hself.le.trans hle)).mpr rfl
  rw [hself] at heq
  rw [← heq] at hcl
  have hn' := (M.eventually_point_iff x
    (fun y => V.markedGroup x (M.value y) ⊆ V.markedGroup x x → M.value y ∈ A)).mpr hn
  obtain ⟨u,hu,ha⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hn').exists
  exact hu.2.1 (Or.inr (ha (hu.2.2.self hu.1).2))

include hQ hI hG hB ht hs in
theorem pathSpecial_of_maximal_periodSubdomain
    (h : Y ∈ maximalMembers (inside (V.periodSubdomain hg G B))) : Y ∈ V.pathSpecial := by
  rw [V.pathSpecial_eq_smooth hs]
  intro Z hlt he
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Y).1
  have hx' := (V.genericByPaths_iff_smooth hs).mpr ⟨hlt.le hx,hm.trans he.symm⟩
  exact h.2 Z (V.subset_periodSubdomain_of_generic hg hQ hI hG hB ht hs hx' (h.1 hx)) hlt

/-- The group and its orbit are both placed using the same path. -/
def placedPeriodPreimage (γ : Path (M.point x) (M.point z)) : Set X :=
  let B := (V.transportedFrame γ).val
  V.periodSubdomain hg (pointGroup V.weight V.label B) B

include hQ hI hs in
theorem isClosed_placedPeriodPreimage (γ : Path (M.point x) (M.point z)) :
    IsClosed (V.placedPeriodPreimage hg γ) :=
  V.isClosed_periodSubdomain hg hQ hI (rational_pointGroup _ _ _ (V.transportedFrame γ).property)
    (V.polarized_transportedFrame γ) (torus_le_pointGroup _ _ _) hs

include hQ hI hs in
theorem pathSpecial_iff_maximal_placedPeriodPreimage (hx : V.GenericByPaths Y x)
    (γ : Path (M.point x) (M.point z)) :
    Y ∈ V.pathSpecial ↔ Y ∈ maximalMembers (inside (V.placedPeriodPreimage hg γ)) := by
  let B := (V.transportedFrame γ).val
  have hB := V.polarized_transportedFrame γ
  have hG := rational_pointGroup V.weight V.label B hB.basis
  have ht := torus_le_pointGroup V.weight V.label B
  refine ⟨fun h => ?_, V.pathSpecial_of_maximal_periodSubdomain hg hQ hI hG hB ht hs⟩
  have ha : x ∈ V.placedPeriodPreimage hg γ := by
    apply (V.mem_periodSubdomain_iff hg hQ γ (V.mem_connectedPatch x)).mpr
    refine ⟨1,Γ.one_mem,?_⟩
    rw [one_mul]
    exact hG.mem_real_orbit_self hB.basis
  refine ⟨V.subset_periodSubdomain_of_generic hg hQ hI hG hB ht hs hx ha,fun Z hZ hlt => ?_⟩
  have he := (V.pointGroup_transportedFrame γ).symm
  have hd : V.dimPointLie x = Module.finrank ℂ (lieSpace hG) :=
    ((V.transportChange γ).image_eq_iff_finrank_eq (V.markedGroup_rational (V.covers x)) hB.basis he.le).mp he
  obtain ⟨y,hy,hm⟩ := (V.group_isGreatest Z).1
  have hh := V.transported_rank hG (V.periodSubdomain_subset_transported hg hQ hI hG hB ht (hZ hy))
  rw [← hd,((V.genericByPaths_iff_smooth hs).mp hx).2] at hh
  rw [V.pathSpecial_eq_smooth hs] at h
  exact h Z hlt (le_antisymm (hm.symm.le.trans hh) (V.group_mono hlt.le))

end
end ZilberPink.Coordinates.Variation
