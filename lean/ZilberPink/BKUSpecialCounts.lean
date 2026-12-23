import ZilberPink.LocalPeriodFibers
import ZilberPink.ReferenceLattice
import ZilberPink.RealDomainAction
import ZilberPink.GenericHodgeVectors
import ZilberPink.FlagOrbit
import ZilberPink.AARReference
import ZilberPink.ClassCounts
import ZilberPink.AlgebraicTransport

/-!
# Counting possible integral translates of a Hodge subdomain

In one local marking, bound the self-pairing of the detecting tensor.
A copy determines the whole group in that marking. This gives a single
neighborhood for all changes of marking, including infinite stabilizers.
-/

/-!
## Pulling a real Hodge orbit back through the period quotient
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

/-! ## Counting integral translates -/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {i x y z : X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    {G : Set (Mat r)} {B : Mat r}

open Tensor Twist

variable (hG : RationalGroup G) (hB : Polarized V.weight V.label (V.Q z) B)
    (ht : hodgeTorus V.weight V.label B ⊆ G) (D : LineDetector G)
    {K : ℕ} (hK : (pairing (liftRep D.m D.k V.weight (V.Q z))
      (proj D.m D.k V.weight D.v) (proj D.m D.k V.weight D.v)).re ≤ (K : ℝ))

omit [IrreducibleSpace X] in
include hB ht in
private theorem same_detector_group {e f : RationalChange r}
    (he : proj D.m D.k V.weight (D.vector e) = proj D.m D.k V.weight (D.vector f)) :
    e.act ⁻¹' G = f.act ⁻¹' G := by
  have hv := supported_of_balanced hB.basis (D.balanced_of_torus hB ht)
  have heq : D.vector e = D.vector f := proj_inj (supported_mulVec e.v hv) (supported_mulVec f.v hv) he
  ext T
  simp only [mem_preimage, D.detects, RationalChange.det_act, D.scalar_iff, heq]

omit [IrreducibleSpace X] in
include hG hB ht hK in
private theorem detector_bounded_iff (e : RationalChange r) (he : e.integral)
    (hq : ∀ u v, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q i) u v)
    (hy : y ∈ V.patch i) :
    MapsTo e.act (V.markedGroup i y) G ↔ proj D.m D.k V.weight (D.vector e) ∈
      boundedVectors (V.tensorVariation D.m D.k).label ((V.tensorVariation D.m D.k).Q i)
        ((V.tensorVariation D.m D.k).H i y) K := by
  let W := V.tensorVariation D.m D.k
  let v := proj D.m D.k V.weight (D.vector e)
  have hi : IntegralVec v := fun t => D.integral_vector e he (idx r D.m D.k V.weight t)
  have hp : Polarized 0 W.label (W.Q i) (W.H i y) := W.polarized i y hy
  have hb : (pairing (W.Q i) v v).re ≤ K := by
    change (pairing (liftRep _ _ _ _) (proj _ _ _ _) (proj _ _ _ _)).re ≤ _
    rw [← rep_isometry D.m D.k V.weight hq, rep_mulVec, D.recover]
    exact hK
  have hs : Supported V.weight (D.vector e) :=
    supported_mulVec e.v (supported_of_balanced hB.basis (D.balanced_of_torus hB ht))
  have hm := (D.containment_iff e he hG hB.basis ht (V.polarized i y hy)).trans
    (balanced_iff_piece (V.polarized i y hy).basis hs)
  exact (hm.trans (hp.piece_zero_iff_step hi.real)).trans
    ⟨fun h => ⟨hi,h,hb⟩, fun h => h.2.1⟩

include hG hB ht hK in
theorem near_subdomain_transport (hs : M.Smooth) (i : X) :
    M.Near i (fun y => ∀ (e : RationalChange r), e.integral →
      (∀ u v, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q i) u v) →
      let A := fun t => e.l * V.H i t ∈ orbitFrames V.label (realIdentityGroup G) B
      (A y → A i) ∧ ((V.tensorVariation D.m D.k).classCount K y =
        (V.tensorVariation D.m D.k).classCount K i → A i → A y)) := by
  classical
  let W := V.tensorVariation D.m D.k
  let S := fun y => boundedVectors W.label (W.Q i) (W.H i y) K
  let v := fun e => proj D.m D.k V.weight (D.vector e)
  let P := fun t y => ∀ (e : RationalChange r), v e = t →
    V.markedGroup i i ⊆ e.act ⁻¹' G → V.markedGroup i y ⊆ e.act ⁻¹' G →
    V.H i y ∈ orbitFrames V.label (realIdentityGroup (e.act ⁻¹' G)) (V.H i i)
  have hf : (S i).Finite := finite_boundedVectors (W.polarized i i (W.covers i)).mem_polarizedFrames K
  have hn (t) : M.Near i (P t) := by
    by_cases h : ∃ e, v e = t ∧ V.markedGroup i i ⊆ e.act ⁻¹' G
    · obtain ⟨f,he,hf⟩ := h
      refine (V.near_real_orbit_of_subset hs (V.covers i) (f.rational_preimage hG) hf).mono
        fun y hy e he' _ => ?_
      rw [V.same_detector_group hB ht D (he'.trans he.symm)]
      exact hy
    · exact M.near_of_forall i fun _ e he hh _ => (h ⟨e,he,hh⟩).elim
  have ha : M.Near i (fun y => ∀ t ∈ S i, P t y) := by
    apply (M.eventually_point_iff i (fun y => ∀ t ∈ S i, P t (M.value y))).mp
    exact (eventually_all_finite hf).mpr fun t _ => (M.eventually_point_iff i _).mpr (hn t)
  refine ((W.near_boundedVectors_subset rfl hs.2 K (W.covers i)).and ha).mono
    fun y hy e he hq => ?_
  have hi := V.detector_bounded_iff hG hB ht D hK e he hq (V.covers i)
  have hh := V.detector_bounded_iff hG hB ht D hK e he hq hy.1.1
  have hu (hv : v e ∈ S y) : e.l * V.H i y ∈
      orbitFrames V.label (realIdentityGroup G) (e.l * V.H i i) :=
    e.mem_real_orbit_mul (fun _ h => h)
      (hy.2 _ (hy.1.2 hv) e rfl (hi.mpr (hy.1.2 hv)) (hh.mpr hv))
  constructor
  · intro h
    have hm := hu (hh.mp (V.mapsTo_of_subdomain hG hB ht hy.1.1 e hq h))
    have hd := ((V.polarized i i (V.covers i)).of_rational_isometry hB e hq).basis
    exact hG.mem_real_orbit_trans (hG.mem_real_orbit_symm hd hm) h
  · intro hc h
    have hv : v e ∈ S i := hi.mp (V.mapsTo_of_subdomain hG hB ht (V.covers i) e hq h)
    change W.classCount K y = W.classCount K i at hc
    rw [W.classCount_eq K hy.1.1, W.classCount_eq K (W.covers i)] at hc
    have heq : S y = S i := eq_of_subset_of_ncard_le hy.1.2 hc.ge hf
    exact hG.mem_real_orbit_trans (hu (heq.symm ▸ hv)) h

end
end ZilberPink.Coordinates.Variation
