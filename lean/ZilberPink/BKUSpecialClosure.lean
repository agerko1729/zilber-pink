import ZilberPink.BKUSpecialComponents

/-!
# Special closure of a period image

Among projected Mumford–Tate subdomains containing the image, the
orbit placed at any generic point is least. In particular it is
independent of the path and generic point in the quotient.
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

variable (hs : M.Smooth) (hi : Γ ≤ V.integralIdentityGroup hs z) {Y : Subvariety X}

/-- The projected domains of rational matrix subgroups, centered at
polarized Hodge structures whose tori they contain. -/
def projectedSubdomains (z : X) (Γ : Subgroup (RationalChange r)) :
    Set (Set (DomainQuotient Γ (V.hodgeDomain z))) :=
  {S | ∃ (G : Set (Mat r)) (B : Mat r), RationalGroup G ∧ G ⊆ V.genericGroup z ∧
    Polarized V.weight V.label (V.Q z) B ∧ hodgeTorus V.weight V.label B ⊆ G ∧
    genericDomain V.weight V.label (V.Q z) G B ⊆ V.hodgeDomain z ∧ S = V.projectedSubdomain z Γ G B}

def placedSubdomain (Γ : Subgroup (RationalChange r)) (γ : Path (M.point x) (M.point z)) :
    Set (DomainQuotient Γ (V.hodgeDomain z)) :=
  let B := (V.transportedFrame γ).val
  V.projectedSubdomain z Γ (pointGroup V.weight V.label B) B

/-- Special closure in the quotient, defined without choosing a generic point. -/
def specialPeriodClosure (Y : Subvariety X) : Set (DomainQuotient Γ (V.hodgeDomain z)) :=
  ⋂₀ {S ∈ V.projectedSubdomains z Γ | V.domainPeriodImage hg (V.hodgeDomain z) Y ⊆ S}

include hQ in
theorem placedSubdomain_subset_of_mem (γ : Path (M.point x) (M.point z))
    (hG : RationalGroup G) (hB : Polarized V.weight V.label (V.Q z) B)
    (ht : hodgeTorus V.weight V.label B ⊆ G) (hx : x ∈ V.periodSubdomain hg G B) :
    V.placedSubdomain Γ γ ⊆ V.projectedSubdomain z Γ G B := by
  obtain ⟨e,he,hm⟩ := (V.mem_periodSubdomain_iff hg hQ γ (V.mem_connectedPatch x)).mp hx
  have hmap := V.mapsTo_of_subdomain hG hB ht (V.covers x) _ (V.isometry_of_level_path hQ γ he) hm
  have hsub : MapsTo e.act (pointGroup V.weight V.label (V.transportedFrame γ).val) G := by
    rw [V.pointGroup_transportedFrame]
    rintro _ ⟨T,hT,rfl⟩
    have h := hmap hT
    change (e.l * (V.transportChange γ).l) * T * ((V.transportChange γ).v * e.v) ∈ G at h
    simpa only [RationalChange.act,mul_assoc] using h
  rw [RationalChange.mul_l,mul_assoc] at hm
  rintro u ⟨C,hC,heq⟩
  let D := e.moveFrame (hQ e he) C
  have ho : D ∈ genericDomain V.weight V.label (V.Q z) G B :=
    hG.mem_real_orbit_trans (e.mem_real_orbit_mul hsub hC) hm
  exact ⟨D,ho,((mk_eq_iff Γ C D).mpr ⟨e,he,fun _ => columnSpace_mul _ _ _⟩).symm.trans heq⟩

include hi

theorem placedSubdomain_isLeast (hx : V.GenericByPaths Y x) (γ : Path (M.point x) (M.point z)) :
    IsLeast {S ∈ V.projectedSubdomains z Γ | V.domainPeriodImage hg (V.hodgeDomain z) Y ⊆ S}
      (V.placedSubdomain Γ γ) := by
  have hle := hi.trans (V.integralIdentityGroup_le_domain hs z)
  have hQ := fun e he => V.integralDomainGroup_isometry hs z e (hle he)
  have hI : ∀ e ∈ Γ, e.integral := fun _ he => (hle he).1.1
  let C := (V.transportedFrame γ).val
  have hC := V.polarized_transportedFrame γ
  have hG := rational_pointGroup V.weight V.label C hC.basis
  have ht := torus_le_pointGroup V.weight V.label C
  obtain ⟨hg',hd⟩ := V.placedDomain_subset hs γ
  rw [V.hodgePeriodImage_eq hg hs]
  refine ⟨⟨⟨_,C,hG,hg',hC,ht,hd,rfl⟩,?_⟩,?_⟩
  · have ha : x ∈ V.placedPeriodPreimage hg γ := by
      apply (V.mem_periodSubdomain_iff hg hQ γ (V.mem_connectedPatch x)).mpr
      refine ⟨1,Γ.one_mem,?_⟩
      rw [one_mul]
      exact hG.mem_real_orbit_self hC.basis
    have h := V.subset_periodSubdomain_of_generic hg hQ hI hG hC ht hs hx ha
    rintro _ ⟨y,hy,rfl⟩
    exact h hy
  · rintro _ ⟨⟨G,B,hG,_,hB,ht,_,rfl⟩,hsub⟩
    exact V.placedSubdomain_subset_of_mem hg hQ γ hG hB ht (hsub ⟨M.point x,hx.1,rfl⟩)

theorem specialPeriodClosure_eq (hx : V.GenericByPaths Y x) (γ : Path (M.point x) (M.point z)) :
    V.specialPeriodClosure hg Y = V.placedSubdomain Γ γ := by
  have h := V.placedSubdomain_isLeast hg hs hi hx γ
  exact Subset.antisymm (sInter_subset_of_mem h.1) (subset_sInter h.2)

theorem isClosed_preimage_specialPeriodClosure (Y : Subvariety X) :
    IsClosed ((V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' V.specialPeriodClosure hg Y) := by
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Y).1
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  rw [V.specialPeriodClosure_eq hg hs hi ((V.genericByPaths_iff_smooth hs).mpr ⟨hx,hm⟩) γ]
  exact V.isClosed_preimage_projectedSubdomain hg hs hi
    (rational_pointGroup _ _ _ (V.transportedFrame γ).property)
    (V.polarized_transportedFrame γ) (torus_le_pointGroup _ _ _)

/-- Definition 4.4 of Baldi, Klingler and Ullmo in the matrix model.
Here components are maximal irreducible closed subsets of the preimage. -/
theorem pathSpecial_iff_component_specialPeriodClosure (Y : Subvariety X) :
    Y ∈ V.pathSpecial ↔ Y ∈ maximalMembers (inside
      ((V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' V.specialPeriodClosure hg Y)) := by
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Y).1
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  have h := (V.genericByPaths_iff_smooth hs).mpr ⟨hx,hm⟩
  rw [V.specialPeriodClosure_eq hg hs hi h γ]
  exact V.pathSpecial_iff_component_at_generic hg hs hi h γ

end
end ZilberPink.Coordinates.Variation
