import ZilberPink.BKUSpecialMaximal
import ZilberPink.BKUImages
import ZilberPink.HodgeClasses.PointStabilizers

/-!
# Special and atypical subvarieties from simultaneous Hodge loci

## Hodge loci in a fixed reference fiber

Test containment of the Hodge torus in a rational algebraic subgroup
after parallel transport along some path. Only translates by actual
monodromy are allowed. Bounded Hodge classes give Zariski closedness.
The irreducible components are special, and every special subvariety
is a component for its generic group in the reference fiber.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set
open private Variation.detector_bounded_iff from ZilberPink.BKUSpecialCounts
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
    {G : Set (Mat r)} {x y i : B.X} {Y : Subvariety B.X}

/-- The locus in the base for one subgroup in the reference fiber.
Use the full Hodge torus and parallel transport in the local system. -/
def locus (G : Set (Mat r)) : Set B.X :=
  {x | ∃ γ : Path (B.M.point x) (B.M.point z),
    hodgeTorus V.weight V.label (V.transportedFrame γ).val ⊆ G}

theorem mem_locus_iff (hG : RationalGroup G) :
    x ∈ locus V z G ↔ ∃ γ : Path (B.M.point x) (B.M.point z),
      MapsTo (V.transportChange γ).act (V.markedGroup x x) G := by
  refine exists_congr fun γ => ?_
  have h : hodgeTorus V.weight V.label (V.transportedFrame γ).val ⊆ G ↔
      pointGroup V.weight V.label (V.transportedFrame γ).val ⊆ G :=
    ⟨pointGroup_le _ _ _ hG, fun h => (torus_le_pointGroup _ _ _).trans h⟩
  rw [V.pointGroup_transportedFrame] at h
  exact h.trans image_subset_iff

/-- In a connected patch the set of possible transports is fixed. -/
private theorem mem_locus_patch (hG : RationalGroup G) (hy : y ∈ V.connectedPatch i) :
    y ∈ locus V z G ↔ ∃ γ : Path (B.M.point i) (B.M.point z),
      MapsTo (V.transportChange γ).act (V.markedGroup i y) G := by
  have h (a b : B.X) (ha : y ∈ V.connectedPatch a) (hb : y ∈ V.connectedPatch b)
      (γ : Path (B.M.point a) (B.M.point z))
      (hm : MapsTo (V.transportChange γ).act (V.markedGroup a y) G) :
      ∃ η : Path (B.M.point b) (B.M.point z),
        MapsTo (V.transportChange η).act (V.markedGroup b y) G := by
    obtain ⟨δ, he⟩ := V.exists_transition_path ha hb
    refine ⟨δ.trans γ, fun T hT => ?_⟩
    rw [V.transportChange_trans, RationalChange.comp_act, he]
    have ha' := V.connectedPatch_subset a ha
    have hb' := V.connectedPatch_subset b hb
    exact hm ((V.transition ha' hb').maps_group (V.compatibility a b y ha' hb') hT)
  rw [mem_locus_iff V z hG]
  exact ⟨fun ⟨γ, hm⟩ => h y i (V.mem_connectedPatch y) hy γ hm,
    fun ⟨γ, hm⟩ => h i y hy (V.mem_connectedPatch y) γ hm⟩

/-- Algebraicity for a single monodromy orbit. No condition on the
level, period map or rational subgroup beyond rationality is needed. -/
theorem isClosed_locus (hG : RationalGroup G) : IsClosed (locus V z G) := by
  let A := locus V z G
  rcases A.eq_empty_or_nonempty with he | ⟨x, γ, ht⟩
  · change IsClosed A
    rw [he]
    exact isClosed_empty
  have hp := V.polarized_transportedFrame γ
  obtain ⟨D⟩ := Tensor.exists_lineDetector hG
  obtain ⟨K, hK⟩ := exists_nat_ge (pairing (Twist.liftRep D.m D.k V.weight (V.Q z))
    (Twist.proj D.m D.k V.weight D.v) (Twist.proj D.m D.k V.weight D.v)).re
  let W := V.tensorVariation D.m D.k
  have hn (i : B.X) : B.M.Near i (fun y => (y ∈ A → i ∈ A) ∧
      (W.classCount K y = W.classCount K i → i ∈ A → y ∈ A)) := by
    let S := fun y => boundedVectors W.label (W.Q i) (W.H i y) K
    have hm (t : B.X) (hi : t ∈ V.connectedPatch i) :
        t ∈ A ↔ ∃ δ : Path (B.M.point i) (B.M.point z),
          Twist.proj D.m D.k V.weight (D.vector (V.transportChange δ)) ∈ S t := by
      rw [show A = locus V z G from rfl, mem_locus_patch V z hG hi]
      exact exists_congr fun δ => Variation.detector_bounded_iff V hG hp ht D hK _
        (V.transportChange_integral δ) (V.transportChange_isometry δ) (V.connectedPatch_subset i hi)
    have hi := V.mem_connectedPatch i
    refine ((V.open_connectedPatch B.smooth i i hi).and
      (W.near_boundedVectors_subset rfl B.smooth.2 K (W.covers i))).mono fun y hy => ?_
    rw [hm i hi, hm y hy.1]
    refine ⟨fun ⟨δ, hδ⟩ => ⟨δ, hy.2.2 hδ⟩, fun hc => ?_⟩
    rw [W.classCount_eq K hy.2.1, W.classCount_eq K (W.covers i)] at hc
    have hf : (S i).Finite := finite_boundedVectors (W.polarized i i (W.covers i)).mem_polarizedFrames K
    have he : S y = S i := eq_of_subset_of_ncard_le hy.2.2 hc.ge hf
    rw [he]
    exact id
  have ha : IsClosed (B.M.value ⁻¹' A) := isOpen_compl_iff.mp ((B.M.isOpen_points_iff _).mpr
    fun x hx => (hn x).mono fun _ h hy => hx (h.1 hy))
  exact B.M.isClosed_of_count_strata (W.isClosed_classCount B.smooth rfl K) ha
    (fun i => (hn i).mono fun _ h he => ⟨h.1, h.2 he⟩)

theorem subset_locus_of_generic (hG : RationalGroup G)
    (hx : V.GenericByPaths Y x) (hm : x ∈ locus V z G) : (Y : Set B.X) ⊆ locus V z G := by
  obtain ⟨γ, hγ⟩ := (mem_locus_iff V z hG).mp hm
  intro y hy
  obtain ⟨δ, _, hδ⟩ := hx.2 y hy
  refine (mem_locus_iff V z hG).mpr ⟨δ.trans γ, fun T hT => ?_⟩
  rw [V.transportChange_trans, RationalChange.comp_act]
  exact hγ (hδ hT)

theorem component_special (hG : RationalGroup G) :
    maximalMembers (inside (locus V z G)) ⊆ V.pathSpecial := by
  rw [V.pathSpecial_eq_smooth B.smooth]
  intro Y h Z hlt he
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Y).1
  have hg := (V.genericByPaths_iff_smooth B.smooth).mpr ⟨hlt.le hx, hm.trans he.symm⟩
  exact h.2 Z (subset_locus_of_generic V z hG hg (h.1 hx)) hlt

/-- The marked group of any point of Y defines a locus containing
all of Y exactly when the point is Hodge generic in Y. -/
theorem generic_iff_subset_locus (hx : x ∈ (Y : Set B.X))
    (γ : Path (B.M.point x) (B.M.point z)) :
    V.GenericByPaths Y x ↔
      (Y : Set B.X) ⊆ locus V z (pointGroup V.weight V.label (V.transportedFrame γ).val) := by
  have hp := V.polarized_transportedFrame γ
  have hG := rational_pointGroup V.weight V.label _ hp.basis
  refine ⟨fun h => subset_locus_of_generic V z hG h ⟨γ,torus_le_pointGroup _ _ _⟩, ?_⟩
  intro hY
  have he := (V.pointGroup_transportedFrame γ).symm
  have hd : V.dimPointLie x = Module.finrank ℂ (lieSpace hG) :=
    ((V.transportChange γ).image_eq_iff_finrank_eq (V.markedGroup_rational (V.covers x)) hp.basis he.le).mp he
  obtain ⟨y, hy, hm⟩ := (V.group_isGreatest Y).1
  obtain ⟨δ, hδ⟩ := (mem_locus_iff V z hG).mp (hY hy)
  have hh := V.transported_rank hG ⟨y, V.covers y, V.transportChange δ,
    V.transportChange_integral δ, V.transportChange_isometry δ, hδ⟩
  rw [← hd] at hh
  exact (V.genericByPaths_iff_smooth B.smooth).mpr
    ⟨hx,le_antisymm ((V.group_isGreatest Y).2 ⟨x,hx,rfl⟩) (hm.symm.le.trans hh)⟩

/-- Any generic point and any path from it to the fixed reference fiber suffice. -/
theorem special_iff_component_at_generic (hx : V.GenericByPaths Y x)
    (γ : Path (B.M.point x) (B.M.point z)) :
    Y ∈ V.pathSpecial ↔ Y ∈ maximalMembers
      (inside (locus V z (pointGroup V.weight V.label (V.transportedFrame γ).val))) := by
  have hp := V.polarized_transportedFrame γ
  have hG := rational_pointGroup V.weight V.label _ hp.basis
  refine ⟨fun h => ?_, fun hh => component_special V z hG hh⟩
  refine ⟨subset_locus_of_generic V z hG hx ⟨γ, torus_le_pointGroup _ _ _⟩, fun Z hZ hlt => ?_⟩
  have ht := (generic_iff_subset_locus V z (Y := Z) (hlt.le hx.1) γ).mpr hZ
  rw [V.pathSpecial_eq_smooth B.smooth] at h
  exact h Z hlt (((V.genericByPaths_iff_smooth B.smooth).mp ht).2.symm.trans
    ((V.genericByPaths_iff_smooth B.smooth).mp hx).2)

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Special subvarieties and rational Hodge tensors

A set of rational mixed tensors lives in one reference fiber. At
each test point use the same transport path for all the tensors.
The test is type (0,0) in the splitting, with no group condition.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
  {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

/-- All rational mixed tensors of type (0,0) in the given frame. -/
def tensors (w : ℤ) (a : Fin r → ℤ) (F : Mat r) : Set (Mixed r) :=
  {x | x.IsHodge w a F}

theorem subset_tensors_iff (hF : F.det ≠ 0) (s : Set (Mixed r)) :
    s ⊆ tensors w a F ↔ hodgeTorus w a F ⊆ Mixed.stabilizer s := by
  constructor
  · intro h T hT
    exact ⟨torus_invertible _ _ _ hF hT, fun x hx => (x.isHodge_iff hF).mp (h hx) T hT⟩
  · intro h x hx
    exact (x.isHodge_iff hF).mpr fun T hT => (h hT).2 x hx

theorem finite_Hodge_stabilizer (hF : Polarized w a Q F) :
    ∃ c : Finset (Mixed r), (∀ x ∈ c, x.InFormat w a ∧ x.IsHodge w a F) ∧
      pointGroup w a F = Mixed.stabilizer (↑c) := by
  obtain ⟨c,hc,he⟩ := finite_stabilizer hF
  have hs : (c : Set (Mixed r)) ⊆ tensors w a F :=
    (subset_tensors_iff hF.basis _).mpr (he ▸ torus_le_pointGroup w a F)
  exact ⟨c, fun x hx => ⟨hc x hx,hs hx⟩,he⟩

/-- The full Mumford–Tate group from the rational Hodge tensors,
as a group of complex matrices. -/
theorem pointGroup_eq_stabilizer (hF : Polarized w a Q F) :
    pointGroup w a F = Mixed.stabilizer (tensors w a F) := by
  refine Subset.antisymm (pointGroup_le _ _ _ (Mixed.rational_stabilizer _)
    ((subset_tensors_iff hF.basis _).mp Subset.rfl)) ?_
  obtain ⟨c,hc,he⟩ := finite_Hodge_stabilizer hF
  rw [he]
  exact fun T hT => ⟨hT.1, fun x hx => hT.2 x (hc x hx).2⟩

variable {B : ModelObj} (V : Variation B.M r) (z : B.X)

/-- Simultaneous Hodge locus using actual parallel transport. -/
def hodgeLocus (s : Set (Mixed r)) : Set B.X :=
  {x | ∃ γ : Path (B.M.point x) (B.M.point z),
    ∀ t ∈ s, t.IsHodge V.weight V.label (V.transportedFrame γ).val}

theorem hodgeLocus_eq (s : Set (Mixed r)) :
    hodgeLocus V z s = locus V z (Mixed.stabilizer s) := by
  ext x
  exact exists_congr fun γ => subset_tensors_iff (V.polarized_transportedFrame γ).basis s

theorem isClosed_hodgeLocus (s : Set (Mixed r)) : IsClosed (hodgeLocus V z s) := by
  rw [hodgeLocus_eq]
  exact isClosed_locus V z (Mixed.rational_stabilizer s)

theorem hodgeComponents_special (s : Set (Mixed r)) :
    maximalMembers (inside (hodgeLocus V z s)) ⊆ V.pathSpecial := by
  rw [hodgeLocus_eq]
  exact component_special V z (Mixed.rational_stabilizer s)

/-- For the converse a finite list of integral classes suffices.
The degree cutoff depends only on the Hodge type. -/
theorem special_iff_hodgeComponent (Y : Subvariety B.X) :
    Y ∈ V.pathSpecial ↔ ∃ c : Finset (Mixed r), (∀ x ∈ c, x.InFormat V.weight V.label) ∧
      Y ∈ maximalMembers (inside (hodgeLocus V z (↑c))) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := V.exists_genericByPaths_smooth (Z := Y) B.smooth
    letI := B.M.pathConnected_points
    let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
    obtain ⟨c,hc,he⟩ := finite_stabilizer (V.polarized_transportedFrame γ)
    refine ⟨c,hc,?_⟩
    rw [hodgeLocus_eq, ← he]
    exact (special_iff_component_at_generic V z hx γ).mp h
  · rintro ⟨c,_,h⟩
    exact hodgeComponents_special V z (↑c) h

/-- A point is Hodge generic precisely when no simultaneous
Hodge locus cuts a proper subset of Y through the point. -/
theorem generic_iff_hodgeLoci (Y : Subvariety B.X) (x : B.X) :
    V.GenericByPaths Y x ↔ x ∈ (Y : Set B.X) ∧
      ∀ c : Finset (Mixed r), (∀ t ∈ c, t.InFormat V.weight V.label) →
        x ∈ hodgeLocus V z (↑c) → (Y : Set B.X) ⊆ hodgeLocus V z (↑c) := by
  constructor
  · intro h
    refine ⟨h.1,fun c _ => ?_⟩
    rw [hodgeLocus_eq]
    exact subset_locus_of_generic V z (Mixed.rational_stabilizer _) h
  · rintro ⟨hx, h⟩
    letI := B.M.pathConnected_points
    let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
    obtain ⟨c,hc,he⟩ := finite_stabilizer (V.polarized_transportedFrame γ)
    apply (generic_iff_subset_locus V z hx γ).mpr
    have ht := h c hc
    rw [hodgeLocus_eq, ← he] at ht
    exact ht ⟨γ,torus_le_pointGroup _ _ _⟩

open DomainQuotient in
/-- The component description with both atypicality clauses in the
same period quotient. No lower bound on period dimension is imposed. -/
theorem atypical_iff_hodgeComponent {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) (Y : Subvariety B.X) :
    Y ∈ BKU.atypical V hg ↔
      (∃ c : Finset (Mixed r), (∀ x ∈ c, x.InFormat V.weight V.label) ∧
        Y ∈ maximalMembers (inside (hodgeLocus V z (↑c)))) ∧
      (V.data.a (whole B.X) - V.data.a Y > V.data.p (whole B.X) - V.data.p Y ∨
        ∀ t ∈ V.domainPeriodImage hg (V.hodgeDomain z) Y,
          ¬ ∃ k, Regular (V.domainPeriodImage hg (V.hodgeDomain z) (whole B.X)) t k) := by
  rw [BKU.atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq]
  simp only [Variation.atypicalByDimension,mem_setOf_eq,special_iff_hodgeComponent V z Y,
    (V.isClosed_domainPeriodImage_of_proper B.smooth hg hp (whole B.X)).closure_eq,
    V.geometricDefect_iff B.smooth hg hl]
  refine and_congr_right fun _ => or_congr ?_ Iff.rfl
  simp only [Data.δ]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    omega
  · intro h
    exact ⟨_,_,rfl,rfl,by omega⟩

end
end ZilberPink.Coordinates.HodgeClasses
