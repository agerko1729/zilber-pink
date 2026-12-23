import ZilberPink.BKUSpecialMaximal
import ZilberPink.RestrictedLevelArithmetic
import ZilberPink.HodgeQuotient
import ZilberPink.MUBased

/-!
# Special closure of a period image

Among projected Mumford–Tate subdomains containing the image, the
orbit placed at any generic point is least. In particular it is
independent of the path and generic point in the quotient.
-/

/-!
## The projected generic subdomain and the special components

Compare Definition 4.4 and Lemma 4.7 of Baldi, Klingler and Ullmo,
*On the distribution of the Hodge locus*. Here subdomains are
expressed by rational matrix groups and the orbits of their real
identity components on polarized flags.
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

/-- A projected orbit as a set of classes in the full Hodge domain quotient. -/
def projectedSubdomain (z : X) (Γ : Subgroup (RationalChange r)) (G : Set (Mat r)) (B : Mat r) :
    Set (DomainQuotient Γ (V.hodgeDomain z)) :=
  Subtype.val ⁻¹' (PolarizedQuotient.mk Γ '' genericDomain V.weight V.label (V.Q z) G B)

theorem preimage_projectedSubdomain (G : Set (Mat r)) (B : Mat r) :
    (V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' V.projectedSubdomain z Γ G B =
      V.periodSubdomain hg G B := rfl

include hs in
/-- The real orbit used at a transported point stays in the full domain. -/
theorem placedDomain_subset (γ : Path (M.point x) (M.point z)) :
    let B := (V.transportedFrame γ).val
    pointGroup V.weight V.label B ⊆ V.genericGroup z ∧
      genericDomain V.weight V.label (V.Q z) (pointGroup V.weight V.label B) B ⊆ V.hodgeDomain z := by
  have hG := V.rational_genericGroup hs z
  have h := pointGroup_le _ _ _ hG (V.torus_transportedFrame γ)
  refine ⟨h,fun C hC => ?_⟩
  obtain ⟨hd,T,hT,hf⟩ := hC
  have ht : T ∈ realIdentityGroup (V.genericGroup z) := JoinedIn.mono hT fun _ hu => ⟨h hu.1,hu.2⟩
  exact hG.mem_real_orbit_trans ⟨hd,T,ht,hf⟩ (V.transportedFrame_mem_hodgeDomain hs γ)

include hi

/-- The preimage of each such orbit is Zariski closed. -/
theorem isClosed_preimage_projectedSubdomain (hG : RationalGroup G)
    (hB : Polarized V.weight V.label (V.Q z) B) (ht : hodgeTorus V.weight V.label B ⊆ G) :
    IsClosed ((V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' V.projectedSubdomain z Γ G B) := by
  have hle := hi.trans (V.integralIdentityGroup_le_domain hs z)
  exact V.isClosed_periodSubdomain hg (fun e he => V.integralDomainGroup_isometry hs z e (hle he))
    (fun _ he => (hle he).1.1) hG hB ht hs

/-- This criterion applies to every choice of generic point and path. -/
theorem pathSpecial_iff_component_at_generic (hx : V.GenericByPaths Y x) (γ : Path (M.point x) (M.point z)) :
    let B := (V.transportedFrame γ).val
    Y ∈ V.pathSpecial ↔ Y ∈ maximalMembers (inside
      ((V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' V.projectedSubdomain z Γ (pointGroup V.weight V.label B) B)) := by
  have hle := hi.trans (V.integralIdentityGroup_le_domain hs z)
  exact V.pathSpecial_iff_maximal_placedPeriodPreimage hg (fun e he => V.integralDomainGroup_isometry hs z e (hle he))
    (fun _ he => (hle he).1.1) hs hx γ

/-- Equivalently, one may use any rational subgroup of the generic
group containing the Hodge torus of a center in the domain. -/
theorem pathSpecial_iff_projected_component (Y : Subvariety X) :
    Y ∈ V.pathSpecial ↔ ∃ (G : Set (Mat r)) (B : Mat r), RationalGroup G ∧ G ⊆ V.genericGroup z ∧
      Polarized V.weight V.label (V.Q z) B ∧ hodgeTorus V.weight V.label B ⊆ G ∧
      genericDomain V.weight V.label (V.Q z) G B ⊆ V.hodgeDomain z ∧
      Y ∈ maximalMembers (inside ((V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' V.projectedSubdomain z Γ G B)) := by
  constructor
  · intro h
    obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Y).1
    letI := M.pathConnected_points
    let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
    have hp := V.polarized_transportedFrame γ
    obtain ⟨hle,hd⟩ := V.placedDomain_subset hs γ
    exact ⟨_,_,rational_pointGroup _ _ _ hp.basis,hle,hp,torus_le_pointGroup _ _ _,hd,
      (V.pathSpecial_iff_component_at_generic hg hs hi ((V.genericByPaths_iff_smooth hs).mpr ⟨hx,hm⟩) γ).mp h⟩
  · rintro ⟨G,B,hG,_,hB,hT,_,hmax⟩
    have hle := hi.trans (V.integralIdentityGroup_le_domain hs z)
    exact V.pathSpecial_of_maximal_periodSubdomain hg (fun e he => V.integralDomainGroup_isometry hs z e (hle he))
      (fun _ he => (hle he).1.1) hG hB hT hs hmax

end
end ZilberPink.Coordinates.Variation

/-! ## Special closure -/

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
