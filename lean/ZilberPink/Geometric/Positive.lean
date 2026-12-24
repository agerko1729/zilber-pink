import ZilberPink.Geometric.Factors
import ZilberPink.Geometric.Density
import ZilberPink.Isolation.Atypical
import ZilberPink.Isolation.Level

/-!
# The positive-period locus

Non-density uses movement in all the factors of a detecting system.
If monodromy is rationally simple, positive period dimension suffices.
At monodromy level above two we obtain finiteness of maximal proper
special members satisfying the movement condition.
-/

/-!
## Loss of orbit dimension when all tested periods vary

Choose finitely many period tests that detect full monodromy orbit
dimension on Hodge-generic members. The weak density theorem excludes
a dense family passing all tests and exhibiting a defect drop.
Induction gives a finite special cover. Above level two one can also
take all proper special members passing the tests.
-/

namespace ZilberPink.Coordinates.Variation
open Set HorizontalDimension OrbitLoss RankSections TopologicalSpace
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X} {Y : Subvariety B.X}
local notation "S" => whole B.X

/-- The loss of orbit rank is at most the loss of monodromy orbit rank. -/
theorem orbit_loss_le_monodromy_loss (W : Subvariety B.X) (z : B.X) :
    V.data.a S - V.data.a W ≤ V.monodromyOrbitRank z - V.restrictedMonodromyRank W := by
  let P := AnchorSpread.piece B W
  let x := Classical.arbitrary P.B.X
  let y := P.val x
  have he : (V.frozenPair y).data.a W = V.pointOrbitRank y + V.restrictedMonodromyRank W := by
    have hh := (V.frozenPair y).pullback_ranks P.regular B.smooth (whole P.B.X)
    rw [P.image_of_whole] at hh
    exact hh.2.symm.trans ((V.pullback P.regular).frozenPair_moving_rank (B := P.B) x)
  have hf : (V.frozenPair y).LocalHodgeRepresentation V :=
    ((V.pullback (B.M.regular_const B.M y)).directSum_quotient_right V rfl).representation
  have h := hf.increment B.smooth (le_whole W)
  rw [he,V.frozenPair_moving_rank y,V.monodromyOrbitRank_constant y z] at h
  omega

/-- On a Hodge-generic member, simultaneous positivity of this finite
family of periods forces full monodromy orbit dimension. -/
def DetectsMonodromy (z : B.X) (P : Subvariety B.X → Prop) : Prop :=
  (∃ (I : Type) (_ : Finite I) (s : I → ℕ) (L : ∀ i, Variation B.M (s i)),
    ∀ W, P W ↔ ∀ i, 0 < (L i).data.p W) ∧
  ∀ W, V.data.a W = V.data.a S → P W → V.restrictedMonodromyRank W = V.monodromyOrbitRank z

theorem simple_detects (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) :
    V.DetectsMonodromy z (fun W => 0 < V.data.p W) :=
  ⟨⟨Unit, inferInstance, fun _ => r, fun _ => V, fun _ => ⟨fun h _ => h, fun h => h ()⟩⟩,
    fun _ => V.restricted_rank_of_simple hs⟩

theorem factors_detect {w : ℤ} {L : List (WeightedVariation B.M w)}
    (hr : V.LocalHodgeRepresentation (WeightedVariation.sum L).V)
    (hm : V.monodromyOrbitRank z ≤ (WeightedVariation.sum L).V.data.a S)
    (hs : ∀ U ∈ L, NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)) ∧
      U.V.OrbitFromMonodromy) :
    V.DetectsMonodromy z (fun W => ∀ U ∈ L, 0 < U.V.data.p W) := by
  refine ⟨⟨Fin L.length, inferInstance, fun i => (L.get i).r, fun i => (L.get i).V, ?_⟩,
    fun _ => V.strongly_positive_rank hr hm hs⟩
  refine fun _ => ⟨fun h i => h _ (L.get_mem i), fun h U hU => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hU
  exact h i

theorem exists_detecting_factors (hn : NeatLevel (V.monodromyGroup z)) :
    ∃ L : List (WeightedVariation B.M 0),
      (∀ U ∈ L, IrreducibleFactors.NeatFactor (B := B) z U) ∧
      V.LocalHodgeRepresentation (WeightedVariation.sum L).V ∧
      V.monodromyOrbitRank z = (WeightedVariation.sum L).V.data.a S ∧
      V.DetectsMonodromy z (fun W => ∀ U ∈ L, 0 < U.V.data.p W) := by
  obtain ⟨L,hL,hr,hm⟩ := V.exists_moving_rank_factors hn
  exact ⟨L,hL,hr,hm,V.factors_detect hr hm.le
    (fun U hU => ⟨(hL U hU).simple, (hL U hU).full.orbitFromMonodromy⟩)⟩

/-- Enlarge a period-defect drop to a source-defect drop, using the
relative fiber dimension inequality. -/
private theorem enlarge_drop {W : Subvariety B.X} (hw : W ≤ Y) (ht : V.data.δ W < V.data.δ Y) :
    ∃ Z ∈ excessive V Y, W ≤ Z := by
  obtain ⟨Z,hz,hwz,he⟩ := exists_relative V hw
  have hp := V.period_mono hwz
  have hf := CodimensionTest.relative_fiber V hz.1 hz.2
  refine ⟨Z,⟨hz.1,?_⟩,hwz⟩
  unfold Data.δ at ht
  rw [source_defect_sdim,source_defect_sdim]
  omega

private theorem finite_below_cover {A : Subvariety B.X → Prop} (Y : Subvariety B.X)
    (h : ∀ T ≤ Y, V.data.a T = V.data.a S →
      ∃ D : Set B.X, IsClosed D ∧ D ⊂ (T : Set B.X) ∧ ∀ W ≤ T, A W → (W : Set B.X) ⊆ D) :
    ∃ F : Set (Subvariety B.X), F.Finite ∧ F ⊆ belowIn V (V.data.a S) Y ∧
      ∀ W ≤ Y, A W → ∃ Z ∈ F, W ≤ Z := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : Closeds B.X))
      (fun _ _ hlt => hlt)
  induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
  | h Y ih =>
    rcases (V.domain_mono (le_whole Y)).eq_or_lt with ha | ha
    swap
    · exact ⟨{Y},finite_singleton _,singleton_subset_iff.mpr ⟨le_rfl,ha⟩,
        fun W hw _ => ⟨Y,mem_singleton _,hw⟩⟩
    obtain ⟨D,hD,hd,hWD⟩ := h Y le_rfl ha
    let I := ↥(maximalMembers (inside D))
    letI : Finite I := (finite_maximalMembers_inside hD).to_subtype
    have hi (i : I) : i.val < Y := (show (i.val : Set B.X) ⊆ D from i.property.1).trans_lt hd
    choose F hF hB hC using fun i : I => ih i.val (hi i) (fun T ht => h T (ht.trans (hi i).le))
    refine ⟨⋃ i, F i,finite_iUnion hF,iUnion_subset (fun i Z hz => ?_),?_⟩
    · exact ⟨(hB i hz).1.trans (hi i).le,(hB i hz).2⟩
    intro W hw hA
    obtain ⟨Z,hz,hW⟩ := exists_maximal_inside hD (hWD W hw hA)
    obtain ⟨T,ht,hwt⟩ := hC ⟨Z,hz⟩ W hW hA
    exact ⟨T,mem_iUnion_of_mem ⟨Z,hz⟩ ht,hwt⟩

namespace DetectsMonodromy

variable {V} {P : Subvariety B.X → Prop} (hP : V.DetectsMonodromy z P)
include hP

theorem mono : Monotone P := by
  obtain ⟨I,hI,s,L,hL⟩ := hP.1
  exact fun W Y hw h => (hL Y).mpr (fun i => ((hL W).mp h i).trans_le ((L i).period_mono hw))

/-- On a Hodge-generic input, the members passing the tests with a
strict source-defect drop lie in a proper closed subset of the input. -/
theorem excess_nondense (ha : V.data.a Y = V.data.a S) :
    closure (ZilberPink.locus {W ∈ excessive V Y | P W}) ⊂ (Y : Set B.X) := by
  let A := {W ∈ excessive V Y | P W}
  have he : ZilberPink.locus A ⊆ (Y : Set B.X) := iUnion₂_subset fun _ h => h.1.1
  refine lt_iff_le_not_ge.mpr ⟨closure_minimal he Y.isClosed,fun hd => ?_⟩
  have hne : ((Y : Set B.X) ∩ univ).Nonempty := by rw [inter_univ]; exact Y.isIrreducible.nonempty
  obtain ⟨I,hI,s,L,hL⟩ := hP.1
  letI := hI
  obtain ⟨W,hw,_,hr,hp,he⟩ := weak_density V L
    (V.monodromyOrbitRank z - sdim Y) isOpen_univ hne (hd.trans (closure_mono (by
      refine iUnion₂_subset fun Z hz t ht => ?_
      have h := V.orbit_loss_le_monodromy_loss Z z
      have h' := hz.1.2
      rw [source_defect_sdim,source_defect_sdim,ha] at h'
      exact mem_iUnion₂.mpr ⟨Z,⟨hz.1.1,(hL Z).mp hz.2,by omega⟩,ht⟩)))
  rw [hP.2 W (hr.trans ha) ((hL W).mpr hp)] at he
  have hh := (sdim_strictMono B.smooth.1).monotone hw
  omega

/-- A period-defect drop can be enlarged, preserving orbit rank, to
a relative member with at least the generic fiber dimension. -/
theorem period_nondense (ha : V.data.a Y = V.data.a S) :
    closure (ZilberPink.locus {W | W ≤ Y ∧ P W ∧ V.data.δ W < V.data.δ Y}) ⊂ (Y : Set B.X) := by
  refine (closure_mono (iUnion₂_subset fun W hw => ?_)).trans_lt (hP.excess_nondense ha)
  obtain ⟨Z,hz,hwz⟩ := V.enlarge_drop hw.1 hw.2.2
  exact fun t ht => mem_iUnion₂.mpr ⟨Z,⟨hz,hP.mono hwz hw.2.1⟩,hwz ht⟩

/-- At any level, finitely many ambient proper special members passing
the tests cover all tested source- and period-defect drops in Y. The
covering members may extend outside Y and need not be atypical. -/
theorem special_cover (Y : Subvariety B.X) :
    ∃ F : Set (Subvariety B.X), F.Finite ∧ F ⊆ {Z ∈ properSpecial (B := B) V | P Z} ∧
      ∀ W ≤ Y, P W → V.data.e W < V.data.e Y ∨ V.data.δ W < V.data.δ Y →
        ∃ Z ∈ F, W ≤ Z := by
  obtain ⟨F,hF,hB,hC⟩ := V.finite_below_cover (A := fun W => P W ∧ V.data.e W < V.data.e Y) Y (by
    intro T ht ha
    refine ⟨_,isClosed_closure,hP.excess_nondense ha,fun W hw h => ?_⟩
    have hy := V.domain_mono (le_whole Y)
    have hd := (sdim_strictMono B.smooth.1).monotone ht
    have he : V.data.e Y ≤ V.data.e T := by
      rw [source_defect_sdim,source_defect_sdim]
      omega
    exact fun x hx => subset_closure (mem_iUnion₂.mpr ⟨W,⟨⟨hw,h.2.trans_le he⟩,h.1⟩,hx⟩))
  choose f hs hf he using V.exists_special_above B.smooth.1
  refine ⟨f '' {Z ∈ F | P Z}, (hF.subset (fun _ h => h.1)).image _, ?_, ?_⟩
  · rintro _ ⟨Z,⟨hz,hp⟩,rfl⟩
    have hl := (hB hz).2
    rw [V.domain_eq_smooth B.smooth (hf Z) (he Z).symm] at hl
    exact ⟨⟨hs Z,lt_of_le_of_ne (le_whole _) (fun h => hl.ne (congrArg _ h))⟩,hP.mono (hf Z) hp⟩
  intro W hw hp ht
  obtain ⟨T,hT,hwt⟩ : ∃ T ∈ excessive V Y, W ≤ T :=
    ht.elim (fun h => ⟨W,⟨hw,h⟩,le_rfl⟩) (V.enlarge_drop hw)
  obtain ⟨Z,hz,htz⟩ := hC T hT.1 ⟨hP.mono hwt hp,hT.2⟩
  have hwz := hwt.trans htz
  exact ⟨f Z,⟨Z,⟨hz,hP.mono hwz hp⟩,rfl⟩,hwz.trans (hf Z)⟩

theorem numerical_nondense :
    closure (ZilberPink.locus {W ∈ V.data.numerical | P W}) ≠ univ := by
  have h := hP.period_nondense (Y := S) rfl
  refine (lt_of_le_of_lt (closure_mono ?_) h).ne
  exact iUnion₂_subset fun W hw => subset_iUnion₂_of_subset W ⟨le_whole W,hw.2,hw.1.2⟩ Subset.rfl

/-- The additional test at singular period values is contained in a
proper closed subset of the base. -/
theorem bku_nondense {x : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel B.smooth x Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    closure (ZilberPink.locus {W ∈ BKU.atypical V hg | P W}) ≠ univ := by
  let A := closure (ZilberPink.locus {W ∈ V.data.numerical | P W})
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have hA : A ≠ univ := hP.numerical_nondense
  have hD := V.domainGeometry B.smooth hg hl
  have he : BKU.atypical V hg = V.data.atypical (inside D) := by
    rw [BKU.atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq B.smooth hg hl,
      V.atypicalByDimension_eq B.smooth hg hl, Variation.chosenCombined,
      V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth B.smooth, V.pathSpecial_eq_smooth B.smooth]
    ext Z
    simp only [mem_union,mem_setOf_eq,Data.atypical,mem_inter_iff,image_subset_iff,inside,D]
  rw [he]
  have hh : ZilberPink.locus {W ∈ V.data.atypical (inside D) | P W} ⊆ A ∪ D := by
    refine iUnion₂_subset fun W hw t ht => ?_
    rcases hw.1 with hn | hd
    · exact .inl (subset_closure (mem_iUnion₂.mpr ⟨W,⟨hn,hw.2⟩,ht⟩))
    exact .inr (hd.2 ht)
  have hx (E : Set B.X) (he : E ≠ univ) : ((whole B.X : Set B.X) ∩ Eᶜ).Nonempty := by
    obtain ⟨y,hy⟩ := nonempty_compl.mpr he
    exact ⟨y,mem_univ _,hy⟩
  obtain ⟨y,_,hy,hy'⟩ := (whole B.X).isIrreducible.2 Aᶜ Dᶜ isClosed_closure.isOpen_compl
    hD.2.1.isOpen_compl (hx A hA) (hx D hD.2.2)
  exact fun he => ((closure_minimal hh (isClosed_closure.union hD.2.1)) (he.ge (mem_univ y))).elim hy hy'

private theorem high_enclosed (hl : MonodromyLevelAboveTwo V z) (ha : V.data.a Y = V.data.a S) :
    ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧
      ∀ W ≤ Y, P W → V.data.a W < V.data.a S → (W : Set B.X) ⊆ D := by
  let Q := AnchorSpread.piece B Y
  let L := V.pullback Q.regular
  have hr : L.data.a (whole Q.B.X) = V.data.a S := by
    rw [(V.pullback_ranks Q.regular B.smooth _).2,Q.image_of_whole,ha]
  let D := closure (ZilberPink.locus {W ∈ excessive V Y | P W})
  have hd : D ⊂ (Y : Set B.X) := hP.excess_nondense ha
  refine ⟨D ∪ ((Y : Set B.X) ∩ Q.Uᶜ),isClosed_closure.union (Y.isClosed.inter Q.isOpen.isClosed_compl),?_,?_⟩
  · have hn : ((Y : Set B.X) ∩ Q.U).Nonempty := by
      rw [inter_comm,←Q.range_val]
      exact range_nonempty _
    obtain ⟨x,hx,hn,hu⟩ := Y.isIrreducible.2 Dᶜ Q.U isClosed_closure.isOpen_compl Q.isOpen
      (not_subset.mp hd.not_ge) hn
    exact lt_of_le_of_ne (union_subset hd.le inter_subset_left) (fun h => (h.ge hx).elim hn (fun h => h.2 hu))
  intro W hw hp hlt x hx
  by_cases h : x ∈ Q.U
  swap
  · exact .inr ⟨hw hx,h⟩
  obtain ⟨y,rfl⟩ := Q.range_val.ge ⟨h,hw hx⟩
  obtain ⟨Z,hZ,hyZ⟩ := lift_on_piece Q hw hx
  obtain ⟨C,hC,hzc,hg⟩ := L.exists_special_above Q.B.smooth.1 Z
  have hc : C < whole Q.B.X := by
    apply lt_of_le_of_ne (le_whole C)
    intro he
    have h := L.domain_eq_smooth Q.B.smooth hzc hg.symm
    rw [he,hr,(V.pullback_ranks Q.regular B.smooth _).2,hZ] at h
    exact hlt.ne h
  have ht := strict_of_level L (MonodromyLevelAbove.pullback_of_orbit_eq hl Q.regular hr y) hC hc
  rw [Q.defect_on_piece,Q.defect_on_piece,Q.image_of_whole] at ht
  have hpc : P (Q.regular.imageClosure C) := hP.mono (show W ≤ Q.regular.imageClosure C by
    rw [← hZ]
    exact closure_mono (image_mono hzc)) hp
  have hCY : Q.regular.imageClosure C ≤ Y :=
    closure_minimal (fun _ h => (Q.range_val.subset (image_subset_range _ _ h)).2) Y.isClosed
  exact .inl (subset_closure (mem_iUnion₂.mpr
    ⟨Q.regular.imageClosure C,⟨⟨hCY,ht⟩,hpc⟩,subset_closure ⟨y,hzc hyZ,rfl⟩⟩))

/-- The threshold on every input is the ambient orbit dimension. -/
theorem finite_maximal_below (hl : MonodromyLevelAboveTwo V z) (Y : Subvariety B.X) :
    {W ∈ maximalMembers (belowIn V (V.data.a S) Y) | P W}.Finite := by
  obtain ⟨F,hF,hB,hC⟩ := V.finite_below_cover (A := fun W => P W ∧ V.data.a W < V.data.a S) Y (by
    intro T _ ha
    obtain ⟨D,hD,hd,h⟩ := hP.high_enclosed hl ha
    exact ⟨D,hD,hd,fun W hw hp => h W hw hp.1 hp.2⟩)
  refine hF.subset fun W hw => ?_
  obtain ⟨Z,hz,hW⟩ := hC W hw.1.1.1 ⟨hw.2,hw.1.1.2⟩
  exact (hW.eq_or_lt.resolve_right (hw.1.2 Z (hB hz))).symm ▸ hz

theorem finite_proper_special (hl : MonodromyLevelAboveTwo V z) :
    {W ∈ maximalMembers (properSpecial (B := B) V) | P W}.Finite := by
  rw [← maximal_below_whole]
  exact hP.finite_maximal_below hl S

/-- Above level two the entire proper special locus passing the tests
is a proper finite union. -/
theorem proper_special_locus (hl : MonodromyLevelAboveTwo V z) :
    let A := {W ∈ properSpecial (B := B) V | P W}
    FiniteLocus A ∧ ZilberPink.locus A ≠ univ := by
  intro A
  have he : (maximalMembers A).Finite := by
    refine (hP.finite_proper_special hl).subset ?_
    rintro W ⟨⟨hw,hp⟩,hn⟩
    exact ⟨⟨hw,fun Z hz h => hn Z ⟨hz,hP.mono h.le hp⟩ h⟩,hp⟩
  refine ⟨finiteLocus_of_finite_max B.smooth.1 A he,?_⟩
  obtain ⟨x,_,hx⟩ := (V.domain_isGreatest S).1
  intro h
  obtain ⟨W,hw,hxW⟩ := mem_iUnion₂.mp (show x ∈ ZilberPink.locus A from h.ge (mem_univ _))
  exact hx.not_lt (((V.domain_isGreatest W).2 ⟨x,hxW,rfl⟩).trans_lt
    (V.domain_lt_of_special_smooth B.smooth hw.1.1 hw.1.2))

end DetectsMonodromy

variable (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
include hs

theorem positive_period_nondense (ha : V.data.a Y = V.data.a S) :
    closure (ZilberPink.locus {W | W ≤ Y ∧ 0 < V.data.p W ∧ V.data.δ W < V.data.δ Y}) ⊂ (Y : Set B.X) :=
  (V.simple_detects hs).period_nondense ha

theorem positive_bku_nondense {x : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel B.smooth x Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    closure (ZilberPink.locus {W ∈ BKU.atypical V hg | 0 < V.data.p W}) ≠ univ :=
  (V.simple_detects hs).bku_nondense hg hl hp

theorem positive_proper_special_locus (hl : MonodromyLevelAboveTwo V z) :
    let A := {W ∈ properSpecial (B := B) V | 0 < V.data.p W}
    FiniteLocus A ∧ ZilberPink.locus A ≠ univ :=
  (V.simple_detects hs).proper_special_locus hl

end
end ZilberPink.Coordinates.Variation
