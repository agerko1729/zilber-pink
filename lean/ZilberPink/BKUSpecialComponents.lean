import ZilberPink.BKUSpecialMaximal
import ZilberPink.RestrictedLevelArithmetic
import ZilberPink.HodgeQuotient
import ZilberPink.MUBased

/-!
# The projected generic subdomain and the special components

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
