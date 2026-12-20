import ZilberPink.LocalPeriodFibers
import ZilberPink.ReferenceLattice
import ZilberPink.RealDomainAction
import ZilberPink.GenericHodgeVectors
import ZilberPink.FlagOrbit
import ZilberPink.AARReference

/-!
# Pulling a real Hodge orbit back through the period quotient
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

/-- The preimage of the projected orbit, with flags identified at the chosen level. -/
def periodSubdomain (G : Set (Mat r)) (B : Mat r) : Set X :=
  (V.polarizedPeriodMap hg ∘ M.point) ⁻¹' (PolarizedQuotient.mk Γ '' genericDomain V.weight V.label (V.Q z) G B)

theorem class_on_connectedPatch (γ : Path (M.point i) (M.point z)) (hy : y ∈ V.connectedPatch i) :
    ∃ C : polarizedFrames V.weight V.label (V.Q z),
      C.val = (V.transportChange γ).l * V.H i y ∧ PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hg (M.point y) := by
  have hi := V.connectedPatch_subset i hy
  have h := (V.polarized i y hi).of_rational_isometry (V.polarized z z (V.covers z))
    (V.transportChange γ) (V.transportChange_isometry γ)
  obtain ⟨δ,hd⟩ := V.exists_transition_path hy (V.mem_connectedPatch y)
  let C : polarizedFrames V.weight V.label (V.Q z) := ⟨_,h.mem_polarizedFrames⟩
  let D : polarizedFrames V.weight V.label (V.Q z) :=
    ⟨_,(V.polarized_transportedFrame (δ.trans γ)).mem_polarizedFrames⟩
  have he : PolarizedQuotient.mk Γ D = V.polarizedPeriodMap hg (M.point y) := by
    apply forget_injective Γ
    rw [forget_mk, V.forget_polarizedPeriodMap, M.value_point, V.chosenPeriodMap_eq_class hg (δ.trans γ)]
    rfl
  refine ⟨C,rfl,?_⟩
  rw [← he, mk_eq_iff]
  refine ⟨1,Γ.one_mem,fun p => ?_⟩
  change step _ ((V.transportChange (δ.trans γ)).l * V.H y y) p =
    (1 : Mat r).mulVec '' step _ ((V.transportChange γ).l * V.H i y) p
  rw [V.transportChange_trans_mul, hd, RationalChange.mul_l, mul_assoc]
  simp only [Matrix.one_mulVec, image_id']
  exact step_mul_congr _ ((columnSpace_mul _ _ _).trans (V.transition_step hi (V.covers y) p))

include hQ in
theorem mem_periodSubdomain_iff (γ : Path (M.point i) (M.point z)) (hy : y ∈ V.connectedPatch i) :
    y ∈ V.periodSubdomain hg G B ↔
      ∃ e ∈ Γ, (e * V.transportChange γ).l * V.H i y ∈ orbitFrames V.label (realIdentityGroup G) B := by
  obtain ⟨C,hc,he⟩ := V.class_on_connectedPatch hg γ hy
  change V.polarizedPeriodMap hg (M.point y) ∈
    PolarizedQuotient.mk Γ '' genericDomain V.weight V.label (V.Q z) G B ↔ _
  rw [← he]
  simp only [RationalChange.mul_l, mul_assoc, ← hc]
  constructor
  · rintro ⟨D,hD,hd⟩
    obtain ⟨e,he,h⟩ := (mk_eq_iff Γ C D).mp hd.symm
    exact ⟨e,he,mem_orbitFrames_of_step_eq (e.moveFrame (hQ e he) C).property.1
      (fun p => (columnSpace_mul _ _ _).trans (h p).symm) hD⟩
  · rintro ⟨e,he,h⟩
    exact ⟨e.moveFrame (hQ e he) C,h,((mk_eq_iff Γ C (e.moveFrame (hQ e he) C)).mpr ⟨e,he,fun _ => columnSpace_mul _ _ _⟩).symm⟩

omit [IrreducibleSpace X] in
theorem mapsTo_of_subdomain (hG : RationalGroup G) (hB : Polarized V.weight V.label (V.Q z) B)
    (ht : hodgeTorus V.weight V.label B ⊆ G) (hy : y ∈ V.patch i) (f : RationalChange r)
    (hf : ∀ u v, pairing (V.Q z) (f.l.mulVec u) (f.l.mulVec v) = pairing (V.Q i) u v)
    (hm : f.l * V.H i y ∈ orbitFrames V.label (realIdentityGroup G) B) :
    MapsTo f.act (V.markedGroup i y) G := by
  have ha := (V.polarized i y hy).of_rational_isometry hB f hf
  obtain ⟨_,T,hT,he⟩ := hm
  apply image_subset_iff.mp
  change f.act '' pointGroup V.weight V.label (V.H i y) ⊆ G
  rw [f.pointGroup_eq (C := f.l * V.H i y) (b := V.label) (fun _ => (columnSpace_mul _ _ _).symm)]
  exact pointGroup_le_of_flag_orbit hG hB ha ht (JoinedIn.target_mem hT).1
    (fun p => (columnSpace_mul _ _ _).symm.trans (he p).symm)

end
end ZilberPink.Coordinates.Variation
