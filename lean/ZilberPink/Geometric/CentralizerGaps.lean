import ZilberPink.HodgeHeight.LinkSpaces
import ZilberPink.MovingPeriods.Regularity
import ZilberPink.PointBounds.Certificates
import ZilberPink.GlobalCounts.MemberFamilies
import ZilberPink.Isolation.Projections

/-!
# Uniform certificates from the restricted monodromy centralizer

Intersect the ambient generic Lie algebra with the normalizer
of restricted monodromy. This constraint has a uniformly bounded
projector denominator on weak optima of a fixed closed input.
Its filtered rank allows the restricted monodromy directions,
the ambient monodromy directions that commute with them, and
the stationary contribution to the ambient orbit.
-/

namespace ZilberPink.Coordinates.Variation
open Set Matrix EndHodge GradingProjector Dominant HorizontalDimension LinkCost
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "E" => whole B.X

private theorem generic_grade (z : B.X) : GradingLie.fiber V z ∈ gen V z :=
  lieSpace_mono (V.markedGroup_rational (V.covers z)) (V.rational_genericGroup B.smooth z)
    (pointGroup_le _ _ _ (V.rational_genericGroup B.smooth z) (V.torus_subset_genericGroup z))
    (grade_mem_lie _ _ _ (V.polarized z z (V.covers z)).basis)

private theorem uniform_generic :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ z : B.X, d ∈ clears V z (gen V z) := by
  letI := B.M.pathConnected_points
  let x := Classical.arbitrary B.X
  let H := V.rational_genericGroup B.smooth x
  obtain ⟨P,_⟩ := exists_projector_lie (V.polarized x x (V.covers x))
    (GradingLie.rational_lie H) (GradingLie.closed_lie H) (generic_grade V x)
  obtain ⟨d,hd,hi⟩ := P.clears
  refine ⟨d,hd,fun z => ?_⟩
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let e := V.transportChange γ
  have he : e.act '' (gen V x : Set (Mat r)) = gen V z := by
    have hr := V.transport_maps_genericGroup γ.symm
    rw [V.transportChange_symm] at hr
    refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (V.transport_maps_genericGroup γ))) ?_
    exact fun T hT => ⟨_,e.reverse.maps_lie hr hT,e.act_reverse T⟩
  rw [←(clears_invariant V).invariant γ he]
  exact ⟨P,hi⟩

variable {A : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (x : A.X)

private theorem centralizer_bound :
    Filtered.rank (parabolicSpace V.label (V.H (f x) (f x)))
      (gen V (f x) ⊓ normalSpace (mon (V.pullback hf) x)) ≤
      (V.pullback hf).monodromyOrbitRank x + V.commutingRank (A := A) (B := B) hf x +
        (V.data.a E - V.restrictedMonodromyRank E) := by
  let W := V.pullback hf
  let H := mon W x
  let G := gen V (f x)
  let M := mon V (f x)
  let R := rest V (f x)
  let C := M ⊓ W.monodromyCentralizer x
  let F := parabolicSpace V.label (V.H (f x) (f x))
  have hm : H ≤ M := V.lie_monodromy_pullback_le hf x
  have hr : R ≤ normalSpace H := by
    intro T ht Y hy
    rw [(ht.2 Y (hm hy)).eq,sub_self]
    exact H.zero_mem
  have hi : G ⊓ normalSpace H ≤ (H ⊔ C) ⊔ R := by
    rintro T ⟨ht,hn⟩
    obtain ⟨Y,hy,S,hs,rfl⟩ := Submodule.mem_sup.mp ((gen_split (B := B) V (f x)).le ht)
    have hy' : Y ∈ normalSpace H := by
      have := (normalSpace H).sub_mem hn (hr hs)
      rwa [add_sub_cancel_right] at this
    exact Submodule.add_mem_sup (W.mem_monodromy_sup_centralizer A.smooth x hm hy hy') hs
  have ha : V.data.a E = V.monodromyOrbitRank (f x) + Filtered.rank F R :=
    V.domain_eq_monodromy_add_centralizer (B := B) (f x)
  have hb : Filtered.rank F (H ⊔ C) = W.monodromyOrbitRank x + V.commutingRank (A := A) (B := B) hf x :=
    W.rank_monodromy_sup_centralizer (B := A) x M
  have hd := (Filtered.rank_mono F hi).trans (Filtered.rank_sup_le F (H ⊔ C) R)
  rw [hb] at hd
  rw [V.moving_rank_whole (f x)]
  change Filtered.rank F (G ⊓ normalSpace H) ≤ W.monodromyOrbitRank x + _ + _
  omega

/-- The mark on the auxiliary smooth model need not attain any
generic rank. The bound is uniform also in the smooth presentation. -/
theorem centralizer_cert_on_weak {D : Set B.X} (hD : IsClosed D) :
    ∃ K : ℕ, ∀ (A : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f),
      hf.imageClosure (whole A.X) ∈ optima (weakDefect (B := B) V) (inside D) →
      ∀ x : A.X, Cert (M := B) V (f x) K
        ((V.pullback hf).monodromyOrbitRank x + V.commutingRank (A := A) (B := B) hf x +
          (V.data.a E - V.restrictedMonodromyRank E)) := by
  obtain ⟨d,hd,hg⟩ := uniform_generic (B := B) V
  obtain ⟨b,hb,hn⟩ := uniform_normal (B := B) V hD
  obtain ⟨C,e,h⟩ := boundedLie_inf r 2
  let N := 1+d.natAbs+b.natAbs
  refine ⟨C*N^e,fun A f hf ho x => ?_⟩
  let W := V.pullback hf
  let L : Fin 2 → Submodule ℂ (Mat r) := ![gen V (f x),normalSpace (mon W x)]
  have hl : ∀ i, BoundedLie V.weight V.label (V.Q (f x)) (V.H (f x) (f x)) (L i) N := by
    intro i
    fin_cases i
    · let H := V.rational_genericGroup B.smooth (f x)
      obtain ⟨P,hP⟩ := hg (f x)
      exact ⟨GradingLie.rational_lie H,GradingLie.closed_lie H,generic_grade V (f x),P,d,hd,by omega,hP⟩
    have he := normal_eq (GradingLie.rational_lie (W.rational_algebraicMonodromy x))
    obtain ⟨P,hP⟩ := hn A hf ho x
    have hr : RationalSpace (normalSpace (mon W x)) := he.symm ▸ GradingLie.rational_lie _
    have hc : GradingLie.Closed (normalSpace (mon W x)) := he.symm ▸ GradingLie.closed_lie _
    exact ⟨hr,hc,generic_normal W x (generic_grade W x),P,b,hb,by omega,hP⟩
  obtain ⟨hr,hc,hG,P,hi⟩ := h (V.polarized _ _ (V.covers (f x))) L N (by omega) hl
  exact ⟨_,P,hr,hc,hG,(Filtered.rank_mono _ (le_inf (iInf_le L 0) (iInf_le L 1))).trans
    (centralizer_bound V hf x),hi⟩

/-- A common denominator bound with the ambient stationary contribution. -/
theorem centralizer_cert {D : Set B.X} (hD : IsClosed D) :
    ∃ K : ℕ, ∀ Z ∈ optima (weakDefect (B := B) V) (inside D), ∀ q : ℤ, V.CentralizerRankLE (B := B) Z q →
      ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧
        Cert (M := B) V x K (V.restrictedMonodromyRank Z + q + (V.data.a E - V.restrictedMonodromyRank E)) := by
  obtain ⟨K,hK⟩ := centralizer_cert_on_weak (B := B) V hD
  refine ⟨K,fun Z hZ q hq => ?_⟩
  let P := AnchorSpread.piece B Z
  obtain ⟨t,_,ht⟩ := ((V.pullback P.regular).group_isGreatest (whole P.B.X)).1
  have hg := (V.pullback_ranks P.regular B.smooth (whole P.B.X)).1
  rw [P.image_of_whole] at hg
  refine ⟨P.val t,(P.range_val.le (mem_range_self t)).2,ht.trans hg,?_⟩
  have hc := hK P.B P.regular (P.image_of_whole.symm ▸ hZ) t
  rw [←V.restrictedMonodromyRank_eq P.regular P.image_of_whole t] at hc
  exact hc.mono le_rfl (add_le_add_left (add_le_add_right (hq t) _) _)

/-- If ambient monodromy accounts for the full orbit dimension,
the restricted monodromy rank and its commuting rank suffice. -/
theorem centralizer_cert_of_moving (hm : V.OrbitFromMonodromy) {D : Set B.X} (hD : IsClosed D) :
    ∃ K : ℕ, ∀ Z ∈ optima (weakDefect (B := B) V) (inside D), ∀ q : ℤ, V.CentralizerRankLE (B := B) Z q →
      ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧
        Cert (M := B) V x K (V.restrictedMonodromyRank Z + q) := by
  obtain ⟨z,hz⟩ := hm
  have he := (V.moving_rank_whole z).trans hz
  simpa only [he,sub_self,add_zero] using centralizer_cert (B := B) V hD

end
end ZilberPink.Coordinates.Variation

/-!
# The commuting rank is independent of the mark and presentation

Transport carries the ambient monodromy Lie algebra and the
restricted centralizer to their counterparts at the new mark.
There the generic group of the pullback normalizes both spaces
and carries the flag to its transported position.
-/

namespace ZilberPink.Coordinates.Variation
open Set Dominant
open private rank_normalized from ZilberPink.PointBounds.Monodromy
open private RationalAdvance.path_rank_transport from ZilberPink.PointBounds.Certificates
open private conjugate_mem_monodromyCentralizer from ZilberPink.BKUAnchorCentralizerIdentity
noncomputable section
variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

private def commuteSpace (x : A.X) := mon V (f x) ⊓ (V.pullback hf).monodromyCentralizer x

private theorem commute_path {x y : A.X} (γ : Path (A.M.point x) (A.M.point y)) :
    V.commutingRank (A := A) (B := B) hf x ≤ V.commutingRank (A := A) (B := B) hf y := by
  let W := V.pullback hf
  let e := W.transportChange γ
  let S := commuteSpace (A := A) (B := B) V hf
  have he : (S x).map (sandwich e.l e.v) ≤ S y := by
    have ha := V.transport_maps_algebraicMonodromy (hf.onPath γ)
    rw [← V.pullback_transportChange hf γ] at ha
    have hr := W.transport_maps_algebraicMonodromy γ.symm
    rw [W.transportChange_symm] at hr
    rintro _ ⟨X,hX,rfl⟩
    change e.act X ∈ S y
    refine ⟨e.maps_lie ha hX.1,fun Y hY => ?_⟩
    have ht := congrArg e.act (hX.2 _ (e.reverse.maps_lie hr hY)).eq
    rw [e.act_mul,e.act_mul,e.act_reverse] at ht
    exact ht
  obtain ⟨_,T,hT,hs⟩ := W.transportedFrame_mem_hodgeDomain A.smooth γ
  have hg : T ∈ W.genericGroup y := realIdentityGroup_subset hT
  have hu := (W.rational_algebraicMonodromy y).groupNormalizer_le (W.normalMonodromy_smooth A.smooth y hg)
  have ht := (V.rational_algebraicMonodromy (f y)).groupNormalizer_le
    (V.normalMonodromy_smooth B.smooth (f y) (V.pullback_genericGroup_le hf y hg))
  have hn : T ∈ normalizer (S y) :=
    ⟨ht.1,fun X hX => ⟨ht.2 X hX.1,conjugate_mem_monodromyCentralizer W y hu hX.2⟩⟩
  let F := parabolicSpace W.label (W.transportedFrame γ).val
  calc
    _ = Filtered.rank F ((S x).map (sandwich e.l e.v)) :=
      (RationalAdvance.path_rank_transport (B := A) W γ (S x)).symm
    _ ≤ Filtered.rank F (S y) := Filtered.rank_mono _ he
    _ = Filtered.rank (parabolicSpace W.label (W.H y y)) (S y) := by
      rw [show F = _ from parabolicSpace_eq_of_step_eq hs,rank_normalized _ _ _ (W.polarized y y (W.covers y)).basis _ hn]
    _ = _ := rfl

theorem commutingRank_constant (x y : A.X) :
    V.commutingRank (A := A) (B := B) hf x = V.commutingRank (A := A) (B := B) hf y := by
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point y)
  exact le_antisymm (commute_path V hf γ) (commute_path V hf γ.symm)

variable {C : ModelObj} {g : C.X → B.X} (hg : C.M.RegularInCharts B.M g)

private theorem commutingRank_le_of_dense_preimage (hd : Dense (g ⁻¹' range f)) (x : A.X) (y : C.X) :
    V.commutingRank (A := A) (B := B) hf x ≤ V.commutingRank (A := C) (B := B) hg y := by
  obtain ⟨D,u,v,hu,hv,ht,eq⟩ := hf.exists_dominant_lift_of_dense hg hd
  let z := Classical.arbitrary D.X
  have he : (V.pullback hf).pullback hu = (V.pullback hg).pullback hv :=
    V.pullback_comp_eq hf hu (hg.comp hv) eq
  have hi : lieSpace ((V.pullback hg).rational_algebraicMonodromy (v z)) ≤
      lieSpace ((V.pullback hf).rational_algebraicMonodromy (u z)) := by
    rw [←(V.pullback hg).pullback_monodromy_lie_of_dense hv ht z,←he]
    exact (V.pullback hf).lie_monodromy_pullback_le hu z
  rw [V.commutingRank_constant hf x (u z),V.commutingRank_constant hg y (v z)]
  let cost (w : B.X) := Filtered.rank (parabolicSpace V.label (V.H w w))
    (mon V w ⊓ (V.pullback hf).monodromyCentralizer (u z))
  change cost (f (u z)) ≤ _
  rw [show f (u z) = g (v z) from congrFun eq z]
  exact Filtered.rank_mono _ (fun _ ht => ⟨ht.1,fun L hL => ht.2 L (hi hL)⟩)

theorem commutingRank_eq_of_piece {Y : Subvariety B.X}
    (he : hf.imageClosure (whole A.X) = Y) (P : SmoothPiece B Y) (x : A.X) (y : P.B.X) :
    V.commutingRank (A := A) (B := B) hf x = V.commutingRank (A := P.B) (B := B) P.regular y := by
  have hd : closure (range f) = (Y : Set B.X) := by
    rw [←he]
    change closure (range f) = closure (f '' univ)
    rw [image_univ]
  exact le_antisymm (V.commutingRank_le_of_dense_preimage hf P.regular (P.dense_preimage hd) x y)
    (V.commutingRank_le_of_dense_preimage P.regular hf (P.dense_above hf hd) y x)

theorem commutingRank_eq_of_image (he : hf.imageClosure (whole A.X) = hg.imageClosure (whole C.X))
    (x : A.X) (y : C.X) :
    V.commutingRank (A := A) (B := B) hf x = V.commutingRank (A := C) (B := B) hg y := by
  let P := AnchorSpread.piece B (hg.imageClosure (whole C.X))
  let z := Classical.arbitrary P.B.X
  exact (V.commutingRank_eq_of_piece hf he P x z).trans (V.commutingRank_eq_of_piece hg rfl P y z).symm

/-- One mark on any smooth presentation with dense image suffices. -/
theorem centralizerRankLE_iff {Y : Subvariety B.X} (he : hf.imageClosure (whole A.X) = Y)
    (x : A.X) (q : ℤ) :
    V.CentralizerRankLE (B := B) Y q ↔ V.commutingRank (A := A) (B := B) hf x ≤ q := by
  let P := AnchorSpread.piece B Y
  have h := V.commutingRank_eq_of_piece hf he P x
  constructor
  · intro hq
    let z := Classical.arbitrary P.B.X
    exact (h z).le.trans (hq z)
  exact fun hq z => (h z).ge.trans hq

end
end ZilberPink.Coordinates.Variation

/-!
# Finiteness from the restricted monodromy centralizer

Compare the filtered monodromy rank lost on restriction with
the filtered rank of the ambient monodromy centralizer. This
comparison works without neatness. A constant summand may give
extra orbit directions. The proof accounts for them before
comparing the ranks.
-/

namespace ZilberPink.Coordinates.Variation
open Set GradingProjector HorizontalDimension
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {D : Set B.X}
local notation "E" => whole B.X
local notation "m" => restrictedMonodromyRank (A := B) V
local notation "a" => V.data.a
local notation "p" => V.data.p

/-- The gap is measured against each larger competitor. The stationary
rank of the whole base is added to the moving and commuting ranks. -/
theorem finite_weak_of_centralizer_gap (hD : IsClosed D) :
    {Z ∈ optima (weakDefect (B := B) V) (inside D) | ∀ T ∈ inside D, Z < T →
      V.CentralizerRankLE (B := B) Z (a T - (a E - m E) - m Z - 1)}.Finite := by
  obtain ⟨K, h⟩ := centralizer_cert (B := B) V hD
  refine finite_of_certificates V hD (fun _ hz => hz.1.1) (fun T ht => ⟨K, ?_⟩)
  rintro Z ⟨hz, hg⟩ hl
  obtain ⟨x, hx, hm, hc⟩ := h Z hz _ (hg T ht hl)
  exact ⟨x, hx, hm, hc.mono le_rfl (by omega)⟩

/-- Weak optimality increases the monodromy orbit rank by at
least two on strict enlargement. No assumption on level is needed. -/
theorem finite_weak_of_centralizer_one (hD : IsClosed D) :
    {Z ∈ optima (weakDefect (B := B) V) (inside D) | V.CentralizerRankLE (B := B) Z 1}.Finite := by
  refine (V.finite_weak_of_centralizer_gap hD).subset ?_
  rintro Z ⟨hz, h⟩
  refine ⟨hz, fun T ht hl x => (h x).trans ?_⟩
  have ha := V.stationary_rank_antitone (le_whole T)
  have hm := hz.2 T ht hl
  have hd := sdim_strictMono B.smooth.1 hl
  dsimp only [weakDefect] at ha hm
  omega

/-- Inclusive threshold on maximal numerical anomalies. Subtract
the period dimension lost from the monodromy orbit dimension lost.
The commuting rank may be as large as that difference. -/
theorem finite_numerical_of_centralizer :
    {Z ∈ maximalMembers V.data.numerical |
      V.CentralizerRankLE (B := B) Z (m E - m Z - (p E - p Z))}.Finite := by
  refine (V.finite_weak_of_centralizer_gap (whole B.X).isClosed).subset ?_
  rintro Z ⟨hz, h⟩
  have ho := Data.numerical_maximal_optimal (V.data_bounds B.smooth) hz
  refine ⟨source_optima_subset_weak V _ ⟨le_whole Z, fun W _ => ho.2 W (mem_univ _)⟩, ?_⟩
  intro T _ hl x
  have hd := sdim_strictMono B.smooth.1 hl
  have hg : V.data.δ E + p Z ≤ V.data.e T + sdim Z :=
    Data.numerical_gap (V.data_bounds B.smooth) hz hl
  rw [source_defect_sdim] at hg
  unfold Data.δ at hg
  exact (h x).trans (by omega)

/-- On any source optimum one extra orbit direction beyond the
member's own orbit rank is allowed. -/
theorem finite_optima_of_centralizer_excess (hD : IsClosed D) :
    {Z ∈ optima V.data.e (inside D) |
      V.CentralizerRankLE (B := B) Z ((a Z - m Z) - (a E - m E) + 1)}.Finite := by
  refine (V.finite_weak_of_centralizer_gap hD).subset ?_
  rintro Z ⟨hz, h⟩
  refine ⟨source_optima_subset_weak V _ hz, fun T ht hl x => (h x).trans ?_⟩
  have ha := hz.2 T ht hl
  have hd := sdim_strictMono B.smooth.1 hl
  simp only [source_defect_sdim] at ha
  omega

open private RankSections.optimal_input from ZilberPink.Isolation.Atypical
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections

/-- This subfamily of the proper-map conjecture includes members
atypical only by singularity. In that case the last summand is one.
For numerical members it is the strict decrease in period defect. -/
theorem finite_atypical_of_centralizer {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    {Z ∈ maximalMembers (BKU.atypical V hg) |
      V.CentralizerRankLE (B := B) Z ((a Z - m Z) - (a E - m E) + max 1 (V.data.δ E - V.data.δ Z))}.Finite := by
  letI := B.M.noetherian
  rw [OrbitLoss.atypical_families hg hl hp]
  have hh := V.domainGeometry B.smooth hg hl
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have hf : (RankSections.inputs (B := B) D).Finite := (finite_maximalMembers_inside hh.2.1).insert _
  refine (V.finite_numerical_of_centralizer.union
    (hf.biUnion (fun T _ => V.finite_optima_of_centralizer_excess T.isClosed))).subset ?_
  rintro Z ⟨hz, hc⟩
  by_cases ht : V.data.δ Z < V.data.δ E
  · have hs : Z ∈ V.data.special := hz.1.elim (fun h => h.1) (fun h => h.1)
    have hm : Z ∈ maximalMembers V.data.numerical := ⟨⟨hs, ht⟩, fun W hw => hz.2 W (Or.inl hw)⟩
    refine Or.inl ⟨hm, fun x => (hc x).trans ?_⟩
    unfold Data.δ at ht ⊢
    omega
  obtain ⟨T, hT, ho, _⟩ := RankSections.optimal_input V hh.2.1 hh.2.2 hz
  rw [max_eq_left (show V.data.δ E - V.data.δ Z ≤ 1 by omega)] at hc
  exact Or.inr (mem_iUnion₂.mpr ⟨T, hT, ho, hc⟩)

/-- The numerical centralizer test cannot treat period-zero
members of a variation of positive period dimension. -/
theorem centralizer_limit {Z : Subvariety B.X} (hB : 0 < p E) (hZ : p Z = 0) :
    ¬ V.CentralizerRankLE (B := B) Z (m E - m Z - (p E - p Z)) := by
  let P := AnchorSpread.piece B Z
  let x := Classical.arbitrary P.B.X
  have h : (V.pullback P.regular).data.p (whole P.B.X) = 0 := by
    rw [V.pullback_period P.regular B.smooth, P.image_of_whole, hZ]
  intro hc
  have hi := (LocalHodgeRepresentation.refl V).rank_of_contracted (A := P.B) (B := B) rfl P.regular h x
  have hb := (V.moving_rank_whole (P.val x)).le.trans (hi.trans (hc x))
  have hm := V.restricted_rank_zero (B := B) hZ
  omega

end
end ZilberPink.Coordinates.Variation
