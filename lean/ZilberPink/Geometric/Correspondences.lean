import ZilberPink.Geometric.CentralizerGaps
import ZilberPink.Geometric.RelativeRank

/-!
# Finiteness with prescribed images in two factors

## Correspondences with excess loss of orbit dimension

For a pair of variations, subtract the joint monodromy orbit
dimension from the sum of the individual dimensions. On restriction,
an increase by d bounds the rank of the Lie normalizer of restricted
monodromy in the generic Lie algebra, modulo the flag stabilizer,
by the ambient Hodge orbit dimension minus d.

On an arbitrary closed input this gives finiteness for weak optima
that maximize shared rank against every enlargement. In particular,
for a pair of pullbacks one may prescribe the two image closures.
The last section applies this to correspondences on curves.
-/

namespace ZilberPink.Coordinates.Correspondences
open Set HorizontalDimension GradingProjector WeightedVariation
open private lift_weak_optimal from ZilberPink.Geometric.Families
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w)
local notation "J" => WeightedVariation.V (U.plus V)
local notation "E" => whole B.X
local notation "m" => Variation.restrictedMonodromyRank (A := B)

/-- For two pullbacks of the same system on a square this is
`FrozenOne.sharedRank`. -/
def sharedRank (Z : Subvariety B.X) : ℤ := m U.V Z + m V.V Z - m J Z

private theorem centralizer_bound (Z : Subvariety B.X) :
    (J).CentralizerRankLE (B := B) Z (m U.V E - m U.V Z + (m V.V E - m V.V Z)) := by
  let P := AnchorSpread.piece B Z
  let x := Classical.arbitrary P.B.X
  let y := P.val x
  let M : Submodule ℂ (Mat (U.r + V.r)) := lieSpace ((J).rational_algebraicMonodromy y)
  have hb := JointCentralizer.generic_blocks U.V V.V (U.weight.trans V.weight.symm) y
  have h := JointCentralizer.upper (U.V.pullback P.regular) (V.V.pullback P.regular)
    (U.weight.trans V.weight.symm) x (G := M)
    (fun _ h => hb _ ((J).lie_algebraicMonodromy_le B.smooth y h))
    ((J).lie_monodromy_pullback_le P.regular x)
  obtain ⟨hl, hr⟩ := U.V.monodromy_projections V.V y (U.weight.trans V.weight.symm)
  change M.map _ = _ at hl hr
  rw [hl, hr] at h
  apply ((J).centralizerRankLE_iff P.regular P.image_of_whole x _).mpr
  rw [U.V.moving_rank_whole y, V.V.moving_rank_whole y]
  exact h

private theorem shared_pullback {A : ModelObj} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (Z : Subvariety A.X) :
    sharedRank (B := A) (pullback hf U) (pullback hf V) Z = sharedRank (B := B) U V (hf.imageClosure Z) := by
  change (U.V.pullback hf).restrictedMonodromyRank Z + (V.V.pullback hf).restrictedMonodromyRank Z -
    ((J).pullback hf).restrictedMonodromyRank Z = _
  simp only [Variation.pullback_restrictedMonodromyRank, sharedRank]

/-- On any irreducible input, weak optima with increased shared
monodromy rank lie in a common proper closed subset. -/
theorem shared_nondense (Y : Subvariety B.X) :
    ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧
      ∀ Z ∈ optima (weakDefect (B := B) J) (inside (Y : Set B.X)),
        sharedRank (B := B) U V Y < sharedRank (B := B) U V Z → (Z : Set B.X) ⊆ D := by
  let P := AnchorSpread.piece B Y
  let L := pullback P.regular U
  let R := pullback P.regular V
  let W := (L.plus R).V
  obtain ⟨K, hK⟩ := W.centralizer_cert (B := P.B) isClosed_univ
  let S := {x ∈ (Y : Set B.X) | Cert (J) x K ((J).data.a Y - 1)}
  have hn := (show Bound (J) Y S from ⟨K, fun _ hx => hx.2⟩).nonDense (fun _ hx => hx.1)
  let O := P.U ∩ (closure S)ᶜ
  obtain ⟨t, ht, ht'⟩ := Y.isIrreducible.2 _ _ P.isOpen isClosed_closure.isOpen_compl
    (by rw [inter_comm]; exact P.nonempty) (not_subset.mp hn)
  refine ⟨(Y : Set B.X) ∩ Oᶜ, Y.isClosed.inter (P.isOpen.inter isClosed_closure.isOpen_compl).isClosed_compl,
    lt_iff_le_not_ge.mpr ⟨inter_subset_left, fun h => (h ht).2 ht'⟩, ?_⟩
  intro Z hZ hg x hx
  refine ⟨hZ.1 hx, fun ho => ?_⟩
  obtain ⟨y, rfl⟩ := P.range_val.ge ⟨ho.1, hZ.1 hx⟩
  obtain ⟨T, hT, hy⟩ := OrbitLoss.lift_on_piece P hZ.1 hx
  obtain ⟨a, ha, hm, hc⟩ := hK T (lift_weak_optimal (J) P hZ hT) _ (centralizer_bound (B := P.B) L R T)
  have he : W.data.a (whole P.B.X) = (J).data.a Y :=
    ((J).pullback_ranks P.regular B.smooth _).2.trans (congrArg (J).data.a P.image_of_whole)
  have hj : sharedRank (B := P.B) L R (whole P.B.X) < sharedRank (B := P.B) L R T := by
    simp only [L, R, shared_pullback, P.image_of_whole, hT]
    exact hg
  unfold sharedRank at hj
  have hcert : Cert W y K ((J).data.a Y - 1) := (hc.of_generic ha hm hy).mono le_rfl (by
    unfold W at he ⊢
    omega)
  exact ho.2 (subset_closure (show P.val y ∈ S from ⟨hZ.1 hx, hcert⟩))

/-- Finitely many weak optima have strictly greater shared rank
than every strict enlargement in the input. -/
theorem finite_shared_optima {D : Set B.X} (hD : IsClosed D) :
    (optima (weakDefect (B := B) J) (inside D) ∩
      optima (fun Z => -sharedRank (B := B) U V Z) (inside D)).Finite := by
  let A := optima (weakDefect (B := B) J) (inside D) ∩
    optima (fun Z => -sharedRank (B := B) U V Z) (inside D)
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) := StrictMono.wellFoundedLT
    (f := fun T : Subvariety B.X => (⟨T, T.isClosed⟩ : TopologicalSpace.Closeds B.X)) (fun _ _ h => h)
  have h (Y : Subvariety B.X) (hY : Y ∈ inside D) : {Z ∈ A | Z ≤ Y}.Finite := by
    induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
    | h Y ih =>
      obtain ⟨T, hT, hl, hb⟩ := shared_nondense (B := B) U V Y
      have hf := (finite_maximalMembers_inside hT).biUnion (fun W hW =>
        ih W (show (W : Set B.X) ⊂ Y from hW.1.trans_lt hl) (fun _ hx => hY (hl.le (hW.1 hx))))
      refine (hf.insert Y).subset ?_
      rintro Z ⟨hZ, hz⟩
      rcases hz.eq_or_lt with rfl | hlt
      · exact .inl rfl
      obtain ⟨W, hw, hzw⟩ := exists_maximal_inside hT
        (hb Z (optimal_restrict hZ.1 hz hY) (neg_lt_neg_iff.mp (hZ.2.2 Y hY hlt)))
      exact .inr (mem_iUnion₂.mpr ⟨W, hw, hZ, hzw⟩)
  refine ((finite_maximalMembers_inside hD).biUnion (fun Y hY => h Y hY.1)).subset ?_
  intro Z hZ
  obtain ⟨Y, hY, hz⟩ := exists_maximal_inside hD hZ.1.1
  exact mem_iUnion₂.mpr ⟨Y, hY, hZ, hz⟩

/-- Finiteness when the increase in shared monodromy rank exceeds
codimension. Neither individual orbit has to retain its full rank. -/
theorem finite_shared_excess (Y : Subvariety B.X) :
    (maximalMembers {Z | Z ≤ Y ∧ sdim Y - sdim Z <
      sharedRank (B := B) U V Z - sharedRank (B := B) U V Y}).Finite := by
  refine (finite_shared_optima (B := B) U V Y.isClosed).subset ?_
  intro Z hz
  have h (T : Subvariety B.X) (ht : T ≤ Y) (hl : Z < T) :
      sdim T - sdim Z < sharedRank (B := B) U V Z - sharedRank (B := B) U V T := by
    have h₁ := hz.1.2
    have h₂ : ¬ sdim Y - sdim T < sharedRank (B := B) U V T - sharedRank (B := B) U V Y :=
      fun hh => hz.2 T ⟨ht, hh⟩ hl
    omega
  refine ⟨⟨hz.1.1, fun T ht hl => ?_⟩, hz.1.1, fun T ht hl => neg_lt_neg ?_⟩
  · have hi := h T ht hl
    have hu := U.V.stationary_rank_antitone hl.le
    have hv := V.V.stationary_rank_antitone hl.le
    have ha := U.V.domain_mono hl.le
    have hb := V.V.domain_mono hl.le
    dsimp only [weakDefect, sharedRank] at hi hu hv ⊢
    omega
  have hi := h T ht hl
  have hd := sdim_strictMono B.smooth.1 hl
  omega

end

noncomputable section
variable {A B C : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
variable {f : C.X → A.X} {g : C.X → B.X}
  (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
local notation "L" => pullback hf U
local notation "R" => pullback hg V
local notation "J" => WeightedVariation.V (WeightedVariation.plus L R)

/-- With fixed image closures on both sides, weak optima of a sum
of pullbacks are finite on every closed input. -/
theorem finite_fixed_images (Y : Subvariety A.X) (T : Subvariety B.X) {D : Set C.X} (hD : IsClosed D) :
    {Z ∈ optima (weakDefect (B := C) J) (inside D) | hf.imageClosure Z = Y ∧ hg.imageClosure Z = T}.Finite := by
  let S := D ∩ f ⁻¹' (Y : Set A.X) ∩ g ⁻¹' (T : Set B.X)
  have hS : IsClosed S := (hD.inter (Y.isClosed.preimage hf.continuous)).inter (T.isClosed.preimage hg.continuous)
  refine (finite_shared_optima (B := C) (L) (R) hS).subset ?_
  rintro Z ⟨ho, hY, hT⟩
  have hz : Z ∈ inside S := fun x hx =>
    ⟨⟨ho.1 hx, hY.le (subset_closure ⟨x, hx, rfl⟩)⟩, hT.le (subset_closure ⟨x, hx, rfl⟩)⟩
  have h := optimal_restrict ho hz (show S ⊆ D from fun _ hx => hx.1.1)
  refine ⟨h, hz, fun W hw hl => neg_lt_neg ?_⟩
  have h₁ : hf.imageClosure W = hf.imageClosure Z := le_antisymm
    (hY.symm ▸ closure_minimal (image_subset_iff.mpr (fun _ hx => (hw hx).1.2)) Y.isClosed)
    (closure_mono (image_mono hl.le))
  have h₂ : hg.imageClosure W = hg.imageClosure Z := le_antisymm
    (hT.symm ▸ closure_minimal (image_subset_iff.mpr (fun _ hx => (hw hx).2)) T.isClosed)
    (closure_mono (image_mono hl.le))
  have he := h.2 W hw hl
  have hd := sdim_strictMono C.smooth.1 hl
  unfold weakDefect at he
  unfold sharedRank
  simp only [WeightedVariation.pullback, Variation.pullback_restrictedMonodromyRank, h₁, h₂] at he ⊢
  omega

open private RankSections.optimal_input from ZilberPink.Isolation.Atypical
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections

/-- Both numerical and singular-image atypicality are included. -/
theorem finite_atypical_fixed_images (Y : Subvariety A.X) (T : Subvariety B.X)
    {z : C.X} {Γ : Subgroup (RationalChange (U.r + V.r))}
    (hΓ : (J).monodromyGroup z ≤ Γ) (hl : (J).DomainLevel C.smooth z Γ)
    (hp : IsProperMap ((J).hodgePeriodMap hΓ C.smooth)) :
    {Z ∈ maximalMembers (BKU.atypical (J) hΓ) | hf.imageClosure Z = Y ∧ hg.imageClosure Z = T}.Finite := by
  letI := C.M.noetherian
  rw [OrbitLoss.atypical_families hΓ hl hp]
  have hh := (J).domainGeometry C.smooth hΓ hl
  let D := (J).chosenPeriodMap hΓ ⁻¹' (J).hodgeSingular hΓ
  have h : (RankSections.inputs (B := C) D).Finite := (finite_maximalMembers_inside hh.2.1).insert _
  refine (h.biUnion (fun W _ => finite_fixed_images (A := A) (B := B) (C := C) U V hf hg Y T W.isClosed)).subset ?_
  rintro Z ⟨hz, hi⟩
  obtain ⟨W, hw, ho, _⟩ := RankSections.optimal_input (J) hh.2.1 hh.2.2 hz
  exact mem_iUnion₂.mpr ⟨W, hw, source_optima_subset_weak (B := C) (J) _ ho, hi⟩

end

noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (Y : Subvariety B.X)
local notation "X₂" => B.product B
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M
local notation "L" => pullback F U
local notation "R" => pullback G V
local notation "J" => WeightedVariation.V (U.externalPair (A := B) (B := B) V)
def square : Subvariety (X₂).X := B.M.productVariety B.M Y Y

local notation "D" => square (B := B) Y

/-- Correspondences dominating each side, with loss of at least two
joint moving directions relative to the square. -/
def doubleDrops : Set (Subvariety (X₂).X) :=
  {Z ∈ inside (D : Set (X₂).X) | (F).imageClosure Z = Y ∧ (G).imageClosure Z = Y ∧
    (J).restrictedMonodromyRank (A := X₂) Z + 2 ≤ (J).restrictedMonodromyRank (A := X₂) D}

theorem finite_curve_correspondences (hd : sdim Y ≤ 1) : (doubleDrops (B := B) U V Y).Finite := by
  refine (finite_fixed_images (A := B) (B := B) (C := X₂) U V F G Y Y (D).isClosed).subset ?_
  rintro Z ⟨hz, hl, hr, hk⟩
  refine ⟨⟨hz, fun W hw hzw => ?_⟩, hl, hr⟩
  have h₁ : sdim ((F).imageClosure Z) ≤ sdim Z := (F).sdim_imageClosure_le Z
  rw [hl] at h₁
  have h₂ : sdim D = sdim Y + sdim Y := B.M.sdim_productVariety B.M Y Y
  have h₃ := sdim_strictMono (X₂).smooth.1 hzw
  have he : W = D := by
    by_contra hn
    have h₄ := sdim_strictMono (X₂).smooth.1 (lt_of_le_of_ne (show W ≤ D from hw) hn)
    omega
  rw [he]
  change weakDefect (B := X₂) J Z < weakDefect (B := X₂) J D
  unfold weakDefect
  omega

def diagonal (B : ModelObj) (x : B.X) : (B.product B).X := ⟨x, x⟩

local notation "δ" => diagonal B

/-- Discard only correspondences containing the full diagonal.
The systems need no simplicity, fullness or generic additivity. -/
theorem finite_curve_intersections (hd : sdim Y ≤ 1) :
    {x : B.X | ∃ Z ∈ doubleDrops (B := B) U V Y,
      ¬ (Y : Set B.X) ⊆ δ ⁻¹' (Z : Set (X₂).X) ∧ δ x ∈ (Z : Set (X₂).X)}.Finite := by
  let S := {Z ∈ doubleDrops (B := B) U V Y | ¬ (Y : Set B.X) ⊆ δ ⁻¹' (Z : Set (X₂).X)}
  have hS : S.Finite := (finite_curve_correspondences (B := B) U V Y hd).subset (fun _ h => h.1)
  have h (Z : Subvariety (X₂).X) (hz : Z ∈ S) : (δ ⁻¹' (Z : Set (X₂).X)).Finite :=
    B.M.finite_proper_curve hd (Z.isClosed.preimage B.M.regular_diagonal.continuous)
      (fun _ hx => (hz.1.1 hx).1) hz.2
  refine (hS.biUnion h).subset ?_
  rintro x ⟨Z, hz, hn, hx⟩
  exact mem_iUnion₂.mpr ⟨Z, ⟨hz, hn⟩, hx⟩

/-- Every correspondence in `OrbitLoss.finite_curve_intersections`
is among those counted above. Its hypotheses imply positive period
dimension on the right as well as on the left. -/
theorem of_full_simple {z : B.X}
    (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hi : V.V.data.a Y < (U.plus V).V.data.a Y) (hd : sdim Y ≤ 1)
    (ha : 1 < U.V.data.a (whole B.X)) {Z : Subvariety (X₂).X}
    (hz : Z ∈ inside (Dominant.rectangle B Y Y)) (hp : 0 < (L).V.data.p Z)
    (hu : (L).V.data.a Z = U.V.data.a (whole B.X))
    (hl : (J).data.a Z < U.V.data.a (whole B.X) + (R).V.data.a Z) :
    Z ∈ doubleDrops (B := B) U V Y ∧ ¬ (Y : Set B.X) ⊆ δ ⁻¹' (Z : Set (X₂).X) := by
  have hL := MovingField.left (B := X₂) (L) (R)
  have hR := MovingField.right (B := X₂) (L) (R)
  obtain ⟨t, ht, hm⟩ := ((J).domain_isGreatest Z).1
  have h₁ := (hL.max_of_max (X₂).smooth ht hm).trans hu
  have h₂ := hR.max_of_max (X₂).smooth ht hm
  have hmatch : (J).pointOrbitRank t = (R).V.pointOrbitRank t :=
    OrbitMatch.of_simple (A := B) (B := B) U V hf hs (x := t.fst) (y := t.snd) h₁
      (hm.trans_lt (hl.trans_eq (congrArg₂ (· + ·) h₁ h₂).symm))
  have hjoin := hm.symm.trans (hmatch.trans h₂)
  have hr : 0 < (R).V.data.p Z :=
    (hp.trans_le (hL.period_le (X₂).smooth Z)).trans_eq (hR.equal_on (A := X₂) hjoin.le).2
  have hdom (T : Subvariety B.X) (hle : T ≤ Y) (ht : 0 < sdim T) : T = Y := by
    by_contra hn
    have := sdim_strictMono B.smooth.1 (lt_of_le_of_ne hle hn)
    omega
  have hp := hp.trans_eq (U.V.pullback_period F B.smooth Z)
  have hr := hr.trans_eq (V.V.pullback_period G B.smooth Z)
  have hfst : (F).imageClosure Z = Y := hdom _ (closure_minimal
    (image_subset_iff.mpr (fun _ hx => (hz hx).1)) Y.isClosed) (hp.trans_le (U.V.period_le_sdim _))
  have hsnd : (G).imageClosure Z = Y := hdom _ (closure_minimal
    (image_subset_iff.mpr (fun _ hx => (hz hx).2)) Y.isClosed) (hr.trans_le (V.V.period_le_sdim _))
  have hu := ((U.V.pullback_ranks F B.smooth Z).2.trans (congrArg U.V.data.a hfst)).symm.trans hu
  rw [hfst] at hp
  have hjoin := hjoin.trans ((V.V.pullback_ranks G B.smooth Z).2.trans (congrArg V.V.data.a hsnd))
  refine ⟨⟨hz, hfst, hsnd, ?_⟩, fun hh => ?_⟩
  · let P := AnchorSpread.piece B Y
    let W := U.V.pullback P.regular
    have hW := (U.V.restrictedFull_iff P.regular P.image_of_whole (Classical.arbitrary P.B.X)).mp
      (U.V.restrictedFull_of_simple hf hs hu hp)
    obtain ⟨y, hy, he⟩ := (V.V.domain_isGreatest Y).1
    let A := V.V.pullback (P.B.M.regular_const B.M y)
    have hw : W.weight = A.weight := U.weight.trans V.weight.symm
    have hadd := (A.directSum_rank_comm W hw (whole P.B.X)).trans
      (W.frozen_sum_rank (A := B) V.V hw.symm hW.orbitFromMonodromy y)
    obtain ⟨x, _, hx⟩ := ((W.directSum A hw).domain_isGreatest (whole P.B.X)).1
    have hprod : (W.directSum A hw).pointOrbitRank x ≤ (J).data.a D :=
      ((J).domain_isGreatest D).2 ⟨⟨P.val x, y⟩, ⟨(P.range_val.le (mem_range_self x)).2, hy⟩, rfl⟩
    rw [hx, hadd, he, (U.V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, hu] at hprod
    have hm := (J).stationary_rank_antitone (B := X₂) (show Z ≤ D from hz)
    dsimp only at hm
    omega
  obtain ⟨x, hx, he⟩ := ((U.plus V).V.domain_isGreatest Y).1
  have hz' : (U.plus V).V.pointOrbitRank x ≤ (J).data.a Z :=
    ((J).domain_isGreatest Z).2 ⟨δ x, hh hx, rfl⟩
  omega

end
end ZilberPink.Coordinates.Correspondences
