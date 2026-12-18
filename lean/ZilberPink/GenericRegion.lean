import ZilberPink.RealDomainAction
import ZilberPink.RealOrbitEquations

/-!
# The image of a generic domain in a larger quotient

A normalizing group of rational isometries can permute the real
orbits in the containment locus. The saturation of one orbit is
closed and agrees locally with that orbit at all its members.
An element identifying two of its flags preserves the orbit.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {G : Set (Mat r)} {B C : Mat r} {Γ : Subgroup (RationalChange r)}
  (hG : RationalGroup G) (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hN : ∀ e ∈ Γ, MapsTo e.act G G)

include hG hB hQ hN in
theorem maps_genericDomain_of_meeting {e : RationalChange r} (he : e ∈ Γ)
    {x y : polarizedFrames w a Q} (hx : x ∈ genericDomain w a Q G B) (hy : y ∈ genericDomain w a Q G C)
    (hf : ∀ p, step a y.val p = e.l.mulVec '' step a x.val p) :
    MapsTo (e.moveFrame (hQ e he)) (genericDomain w a Q G B) (genericDomain w a Q G C) := by
  have hz : e.l * x.val ∈ orbitFrames a (realIdentityGroup G) C :=
    mem_orbitFrames_of_step_eq (e.moveFrame (hQ e he) x).property.1
      (fun p => (columnSpace_mul _ _ _).trans (hf p).symm) hy
  exact fun _ h => e.maps_real_orbit_of_meeting hG hG (hN e he) hB.basis hx hz h

include hG hB hQ hN in
/-- In particular, an identification between two flags of the
same orbit maps the entire orbit onto itself. -/
theorem image_genericDomain_of_meeting (hC : Polarized w a Q C) {e : RationalChange r} (he : e ∈ Γ)
    {x y : polarizedFrames w a Q} (hx : x ∈ genericDomain w a Q G B) (hy : y ∈ genericDomain w a Q G C)
    (hf : ∀ p, step a y.val p = e.l.mulVec '' step a x.val p) :
    e.moveFrame (hQ e he) '' genericDomain w a Q G B = genericDomain w a Q G C := by
  refine Subset.antisymm (image_subset_iff.mpr (maps_genericDomain_of_meeting hG hB hQ hN he hx hy hf)) ?_
  intro z hz
  have h := maps_genericDomain_of_meeting hG hC hQ hN (Γ.inv_mem he) hy hx
    (fun p => (e.reverse_image (hf p).symm).symm)
  refine ⟨_, h hz, Subtype.ext ?_⟩
  change e.l * (e.v * z.val) = z.val
  rw [← mul_assoc, e.lv, one_mul]

include hG hB hQ hN in
/-- For a normalizing subgroup, global preservation of the
domain is equivalent to preserving the orbit of its center. -/
theorem preimage_genericDomain_eq_iff :
    mk Γ ⁻¹' (mk Γ '' genericDomain w a Q G B) = genericDomain w a Q G B ↔
      ∀ e ∈ Γ, e.l * B ∈ orbitFrames a (realIdentityGroup G) B := by
  let C : polarizedFrames w a Q := ⟨B, hB.mem_polarizedFrames⟩
  have hc : C ∈ genericDomain w a Q G B := hG.mem_real_orbit_self hB.basis
  constructor
  · intro h e he
    change e.moveFrame (hQ e he) C ∈ genericDomain w a Q G B
    rw [← h]
    exact ⟨C, hc, (mk_eq_iff Γ C (e.moveFrame (hQ e he) C)).mpr ⟨e, he, fun _ => columnSpace_mul ..⟩⟩
  · intro h
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨e, he, hf⟩ := (mk_eq_iff Γ y x).mp hxy
    have hm := e.maps_real_orbit_of_meeting hG hG (hN e he) hB.basis (hG.mem_real_orbit_self hB.basis) (h e he)
    exact mem_orbitFrames_of_step_eq x.property.1 (fun p => (hf p).trans (columnSpace_mul ..).symm) (hm hy)

include hG hB hT hQ hN in
theorem preimage_genericDomain_subset :
    mk Γ ⁻¹' (mk Γ '' genericDomain w a Q G B) ⊆ containmentLocus w a Q G := by
  rintro x ⟨y, hy, heq⟩
  obtain ⟨e, he, hf⟩ := (mk_eq_iff Γ y x).mp heq
  obtain ⟨S, hS, hs, ht⟩ := hG.genericDomain_subset_containmentLocus hB hT hy
  refine ⟨e.l * S, hS.of_rational_isometry hS e (hQ e he), fun p => ?_, ?_⟩
  · rw [hf, hs]
    exact (columnSpace_mul _ _ _).symm
  · have h := pointGroup_le w a S hG ht
    have he' : e.act '' pointGroup w a S = pointGroup w a (e.l * S) :=
      e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
    apply (torus_le_pointGroup _ _ _).trans
    rw [← he']
    exact image_subset_iff.mpr (fun _ hu => hN e he (h hu))

include hG hB hT hQ hN in
theorem eventually_mem_genericDomain {x : polarizedFrames w a Q} (hx : x ∈ genericDomain w a Q G B) :
    ∀ᶠ y in 𝓝 x, mk Γ y ∈ mk Γ '' genericDomain w a Q G B → y ∈ genericDomain w a Q G B := by
  obtain ⟨S, hS, hf, ht⟩ := hG.genericDomain_subset_containmentLocus hB hT hx
  have hs := mem_orbitFrames_of_step_eq hS.basis (fun p => (hf p).symm) hx
  have hn := hG.eventually_real_orbit_of_containment hS ht x.property.1 hf
  filter_upwards [(continuous_subtype_val.tendsto x).eventually hn] with y hy he
  exact hG.mem_real_orbit_trans (hy (preimage_genericDomain_subset hG hB hT hQ hN he)) hs

include hG hB hT hQ hN in
theorem isClosed_preimage_genericDomain :
    IsClosed (mk Γ ⁻¹' (mk Γ '' genericDomain w a Q G B)) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hsub := preimage_genericDomain_subset hG hB hT hQ hN
  obtain ⟨S, hS, hf, ht⟩ := closure_minimal hsub (hG.isClosed_containmentLocus w a Q) hx
  have hs : x ∈ genericDomain w a Q G S :=
    mem_orbitFrames_of_step_eq x.property.1 hf (hG.mem_real_orbit_self hS.basis)
  have hn := hG.eventually_real_orbit_of_containment hS ht x.property.1 hf
  obtain ⟨y, hy, hh⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((continuous_subtype_val.tendsto x).eventually hn)).exists
  have hy' : y ∈ genericDomain w a Q G S := hh (hsub hy)
  obtain ⟨z, hz, heq⟩ := hy
  obtain ⟨e, he, he'⟩ := (mk_eq_iff Γ y z).mp heq.symm
  refine ⟨e.moveFrame (hQ e he) x, maps_genericDomain_of_meeting hG hS hQ hN he hy' hz he' hs, ?_⟩
  exact ((mk_eq_iff Γ x (e.moveFrame (hQ e he) x)).mpr ⟨e, he, fun p => columnSpace_mul _ _ _⟩).symm

include hG hB hT hQ hN in
theorem isClosed_image_genericDomain : IsClosed (mk Γ '' genericDomain w a Q G B) :=
  (isOpenQuotientMap Γ hQ).isQuotientMap.isClosed_preimage.mp
    (isClosed_preimage_genericDomain hG hB hT hQ hN)

end ZilberPink.Coordinates.PolarizedQuotient
