import ZilberPink.OrbitLoss.Defect
import ZilberPink.PeriodOrderFibers
import ZilberPink.Geometric.Density
import ZilberPink.Geometric.Factors
import ZilberPink.FrozenPowerPeriod

/-!
# Finitely many families of period fibers

At neat level every optimal member lifts on a dense open to a
component of a fiber for one of finitely many auxiliary variations
on smooth pieces. The theorem gives no finiteness of the set of
fiber values.
-/

/-! ## Enlarging an entire subvariety inside a period fiber -/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {s : ℕ} (U : Variation B.M s) {W Y : Subvariety B.X}

/-- The lower dimension bound holds for an enlargement containing all of
the prescribed contracted member, including if that member is singular. -/
theorem exists_large_flat_extension (h : W ≤ Y) (hw : U.data.p W = 0) :
    ∃ H, W ≤ H ∧ H ≤ Y ∧ U.data.p H = 0 ∧ sdim Y - U.data.p Y ≤ sdim H := by
  obtain ⟨x,hx⟩ := W.isIrreducible.1
  let V := U.frozenPair x
  let C := (U.asWeighted.freeze x).V
  obtain ⟨H, hh, hy, ha, hd⟩ := V.exists_same_orbit_extension (B := B) h
  have he : V.data.p = U.data.p := ShortPower.period_frozenPair (A := B) U.asWeighted x
  have hp : V.data.p W = 0 := by rwa [he]
  have hx' : point x ≤ W := singleton_subset_iff.mpr hx
  have ht := V.domain_eq_smooth B.smooth hx' (V.group_eq_of_period_zero_smooth B.smooth hp hx')
  have hc : C.data.p H = 0 := ShortPower.period_freeze (A := B) U.asWeighted x H
  have hr : V.LocalHodgeRepresentation C := (C.directSum_quotient_left U rfl).representation
  have hl := hr.period_add_orbit_le_of_zero B.smooth hc
  have hm := C.domain_mono (hx'.trans hh)
  have hj : C.data.a (point x) = V.data.a (point x) := by
    rw [C.domain_point, V.domain_point]
    exact (U.pullback_pointOrbitRank (B.M.regular_const B.M x) x).trans (U.frozenPair_point x).symm
  rw [he, ha] at hl
  rw [hj, ht] at hm
  rw [he] at hd
  have hn : 0 ≤ U.data.p H := Int.natCast_nonneg _
  exact ⟨H, hh, hy, by omega, by omega⟩

/-- Maximal contracted members through a point are exactly the components
of its fiber in the given input, for the quotient by actual monodromy. -/
theorem maximal_flat_iff_period_component {z x : B.X} (hx : x ∈ (W : Set B.X)) :
    W ∈ maximalMembers {H | H ≤ Y ∧ U.data.p H = 0} ↔
      W ∈ maximalMembers (inside ((Y : Set B.X) ∩
        {y | U.chosenPeriodMap (z := z) le_rfl y = U.chosenPeriodMap (z := z) le_rfl x})) := by
  let f := U.chosenPeriodMap (z := z) le_rfl
  have he (H : Subvariety B.X) (hh : W ≤ H) :
      H ≤ Y ∧ U.data.p H = 0 ↔ H ∈ inside ((Y : Set B.X) ∩ {y | f y = f x}) := by
    constructor
    · exact fun h y hy => ⟨h.1 hy, U.chosenPeriodMap_constant_on le_rfl B.smooth h.2 hy (hh hx)⟩
    intro h
    refine ⟨fun _ hy => (h hy).1, U.period_eq_zero_of_chosenPeriodMap_constant (z := z) le_rfl ?_⟩
    exact fun _ ha _ hb => (h ha).2.trans (h hb).2.symm
  exact ⟨fun h => ⟨(he W le_rfl).mp h.1, fun H hm hl => h.2 H ((he H hl.le).mpr hm) hl⟩,
    fun h => ⟨(he W le_rfl).mpr h.1, fun H hm hl => h.2 H ((he H hl.le).mp hm) hl⟩⟩

end
end ZilberPink.Coordinates.Variation

/-!
## Generic fibers and weak optimality

For a fixed partition of the moving factors the excluded set is
chosen before the member. It contains the exceptional fibers and
the closure of the members with unexpectedly small weak defect.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set
noncomputable section

variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r)

def weakDefect (W : Subvariety B.X) := V.restrictedMonodromyRank W - sdim W

theorem fiber_stratum {I : Type} [Finite I] {k : I → ℕ} (L : ∀ i, Variation B.M (k i))
    (U : Variation B.M s) (Y : Subvariety B.X) (b : ℤ)
    (h₀ : ∀ W ≤ Y, U.data.p W = 0 → V.restrictedMonodromyRank W ≤ b)
    (h₁ : ∀ Z ≤ Y, V.data.a Z = V.data.a Y → (∀ i, 0 < (L i).data.p Z) →
      b + U.data.p Z ≤ V.restrictedMonodromyRank Z) :
    ∃ O, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ W ∈ optima (weakDefect (B := B) V) (inside (Y : Set B.X)),
        ((W : Set B.X) ∩ O).Nonempty → U.data.p W = 0 → (∀ i, 0 < (L i).data.p W) →
          V.restrictedMonodromyRank W = b ∧ sdim W = sdim Y - U.data.p Y ∧
          ∀ T ≤ Y, W < T → 0 < U.data.p T := by
  obtain ⟨G,hG,hne,hb⟩ := U.exists_relative_open_fiber_bound Y
  let t := sdim Y - U.data.p Y
  let α := b - t
  let F := {Z : Subvariety B.X | Z ≤ Y ∧ (∀ i, 0 < (L i).data.p Z) ∧ weakDefect V Z < α}
  have hn : ¬ (Y : Set B.X) ⊆ closure (locus F) := by
    intro hd
    obtain ⟨Z,hZ,hg,ha,hp,he⟩ := weak_density V L α hG hne hd
    have hl := h₁ Z hZ ha hp
    have hh := hb Z hZ hg
    unfold α t at he
    omega
  let O := G ∩ (closure (locus F))ᶜ
  refine ⟨O,hG.inter isClosed_closure.isOpen_compl,
    Y.isIrreducible.2 _ _ hG isClosed_closure.isOpen_compl hne (not_subset.mp hn),?_⟩
  rintro W hw ⟨x,hx,hg,hx'⟩ hflat hp
  have hlo : α ≤ weakDefect V W := le_of_not_gt fun ht =>
    hx' (subset_closure (mem_iUnion₂.mpr ⟨W,⟨hw.1,hp,ht⟩,hx⟩))
  obtain ⟨T,hwt,ht,hpt,hd⟩ := U.exists_large_flat_extension hw.1 hflat
  have he : W = T := hwt.eq_or_lt.resolve_right fun hh => by
    have hi := hw.2 T ht hh
    have hu := h₀ T ht hpt
    dsimp only [weakDefect,α,t] at hi hlo
    omega
  subst T
  have hu := h₀ W hw.1 hflat
  have he := hb W hw.1 ⟨x,hx,hg⟩
  dsimp only [weakDefect,α,t] at hlo
  refine ⟨by omega,by omega,fun T ht hh => ?_⟩
  have hd' := sdim_strictMono B.smooth.1 hh
  have hp' := hb T ht ⟨x,hh.le hx,hg⟩
  omega

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Comparing weak and source defects on nested subvarieties -/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- A frozen fiber contributes its point rank in addition to all moving
directions, even when the fiber lies outside the input. -/
private theorem frozenPair_lower (y : B.X) (W : Subvariety B.X) :
    V.pointOrbitRank y + V.restrictedMonodromyRank W ≤ (V.frozenPair y).data.a W := by
  let P := AnchorSpread.piece B W
  let x := Classical.arbitrary P.B.X
  let C := V.asWeighted.freeze y
  let T := C.V.pullback P.regular
  let R := V.pullback P.regular
  let J := T.directSum R rfl
  have ht : T.data.a (whole P.B.X) = V.pointOrbitRank y := by
    obtain ⟨t, _, he⟩ := (T.domain_isGreatest (whole P.B.X)).1
    exact he.symm
  have hz : T.monodromyOrbitRank x = 0 :=
    C.V.restricted_rank_zero (ShortPower.period_freeze V.asWeighted y W)
  have h := JointCentralizer.lower T R rfl x
  rw [ht, hz, sub_zero] at h
  have hh := (T.directSum_quotient_right R rfl).representation.monodromy_rank_le (B := P.B) x
  have he := ((V.frozenPair y).pullback_ranks P.regular B.smooth (whole P.B.X)).2
  rw [P.image_of_whole] at he
  rw [← he, add_comm]
  change R.monodromyOrbitRank x + V.pointOrbitRank y ≤ J.data.a (whole P.B.X)
  exact (add_le_add hh h).trans_eq (J.domain_eq_monodromy_add_centralizer x).symm

/-- The stationary orbit dimension cannot increase on passing to a larger
input. The smaller variety may be contained in the singular locus of the larger. -/
theorem stationary_rank_antitone :
    Antitone (fun Y : Subvariety B.X => V.data.a Y - V.restrictedMonodromyRank Y) := by
  intro W Y h
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  let y := P.val x
  have he : (V.frozenPair y).data.a Y = V.pointOrbitRank y + V.restrictedMonodromyRank Y := by
    have hh := ((V.frozenPair y).pullback_ranks P.regular B.smooth (whole P.B.X)).2
    rw [P.image_of_whole] at hh
    exact hh.symm.trans ((V.pullback P.regular).frozenPair_moving_rank (B := P.B) x)
  have hl := V.frozenPair_lower y W
  have hf : (V.frozenPair y).LocalHodgeRepresentation V :=
    ((V.pullback (B.M.regular_const B.M y)).directSum_quotient_right V rfl).representation
  have hi := hf.increment B.smooth h
  rw [he] at hi
  dsimp only
  omega

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.HorizontalDimension

/-- Optimality for source defect implies weak optimality on the same input. -/
theorem source_optima_subset_weak {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    (A : Set (Subvariety B.X)) :
    optima V.data.e A ⊆ optima (weakDefect (B := B) V) A := by
  intro W hW
  refine ⟨hW.1, fun T hT hlt => ?_⟩
  have hi := V.stationary_rank_antitone hlt.le
  have hh := hW.2 T hT hlt
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at hh
  dsimp only [weakDefect] at hi ⊢
  omega

end ZilberPink.Coordinates.HorizontalDimension

/-! ## Weak optima over a dense open set are maximal contracted members -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set WeightedVariation
open private Variation.empty_orbit from ZilberPink.Geometric.Factors
noncomputable section

variable {B : ModelObj} {r : ℕ}
local notation "M" => WeightedVariation B.M 0
local notation "b" => whole B.X

private theorem flat_sum (W : Subvariety B.X) (T : List M) (h : ∀ U ∈ T, U.V.data.p W = 0) :
    (sum T).V.data.p W = 0 := by
  induction T with
  | nil =>
    have ht := (empty B.M 0).V.restrictedMonodromyRank_bounds W
    have he := Variation.empty_orbit 0 W
    have hpos : 0 ≤ (empty B.M 0).V.data.p W := Int.natCast_nonneg _
    change (empty B.M 0).V.data.p W = 0
    omega
  | cons U T ih =>
    have h₁ := U.V.restricted_rank_zero (h U (List.mem_cons_self ..))
    have h₂ := (sum T).V.restricted_rank_zero (ih fun Z hz => h Z (List.mem_cons_of_mem _ hz))
    have ht := (Variation.plus_monodromy_bounds U (sum T) W).1
    have he := ((U.plus (sum T)).V.restrictedMonodromyRank_bounds W).1
    have hpos : 0 ≤ (U.plus (sum T)).V.data.p W := Int.natCast_nonneg _
    change (U.plus (sum T)).V.data.p W = 0
    omega

theorem ranked_stratum (V : Variation B.M r) {z : B.X} (hn : NeatLevel (V.monodromyGroup z)) :
    ∃ (F : Finset M) (O : Set B.X), IsOpen O ∧ O.Nonempty ∧
      (∀ U ∈ F, V.LocalHodgeRepresentation U.V) ∧
      ∀ W ∈ optima (weakDefect (B := B) V) (inside (univ : Set B.X)), ((W : Set B.X) ∩ O).Nonempty →
        ∃ U ∈ F, U.V.data.p W = 0 ∧
          V.monodromyOrbitRank z = V.restrictedMonodromyRank W + U.V.monodromyOrbitRank z ∧
          sdim W = sdim b - U.V.data.p b ∧ ∀ T, W < T → 0 < U.V.data.p T := by
  classical
  obtain ⟨L,hL,hV,hv,h⟩ := V.exists_period_splitting (B := B) hn
  let I := ↥(L.toFinset.powerset)
  let J := fun i : I => L.filter fun u => decide (u ∈ i.val)
  let T := fun i : I => L.filter fun u => !decide (u ∈ i.val)
  let D := fun i => sum (T i)
  have hD (i) : V.LocalHodgeRepresentation (D i).V :=
    hV.trans (representation_sum _ fun _ hu => (quotient_of_mem (List.mem_filter.mp hu).1).representation)
  have he (i : I) : ∃ O : Set B.X, IsOpen O ∧ O.Nonempty ∧
      ∀ W ∈ optima (weakDefect (B := B) V) (inside (univ : Set B.X)),
        ((W : Set B.X) ∩ O).Nonempty → (D i).V.data.p W = 0 → (∀ U ∈ J i, 0 < U.V.data.p W) →
        V.monodromyOrbitRank z = V.restrictedMonodromyRank W + (D i).V.monodromyOrbitRank z ∧
        sdim W = sdim b - (D i).V.data.p b ∧ ∀ Z, W < Z → 0 < (D i).V.data.p Z := by
    have perm : ((J i) ++ (T i)).Perm L := List.filter_append_perm _ _
    obtain ⟨h₀,h₁⟩ := h (J i) (T i) perm
    let S := (J i).toFinset
    let A := fun U : S => U.val.V
    obtain ⟨O,ho,⟨x,_,hx⟩,ht⟩ := fiber_stratum V A (D i).V b ((sum (J i)).V.data.a b)
      (fun W _ => h₀ W) (fun Z _ hz hp => h₁ Z hz fun U hu => hp ⟨U,List.mem_toFinset.mpr hu⟩)
    refine ⟨O,ho,⟨x,hx⟩,fun W hw hne hz hp => ?_⟩
    obtain ⟨hr,hd,hm⟩ := ht W hw hne hz (fun U => hp U.val (List.mem_toFinset.mp U.property))
    refine ⟨le_antisymm ?_ ?_,hd,fun T ht => hm T (le_whole T) ht⟩
    · have same : SpinSweep.Preserves (B := B) (sum L) (sum (J i ++ T i)) :=
        .of_both (representation_sum _ fun _ hu => (quotient_of_mem (perm.mem_iff.mp hu)).representation)
          (representation_sum _ fun _ hu => (quotient_of_mem (perm.mem_iff.mpr hu)).representation)
      have full : (D i).V.restrictedMonodromyRank b = (D i).V.data.a b := by
        apply Variation.sum_orbit_of_full
        intro R hR
        have h' := hL _ (List.mem_filter.mp hR).1
        exact (R.V.restricted_rank_of_simple h'.simple rfl h'.positive).trans
          (h'.full.orbitFromMonodromy.at_point z)
      rw [hv,same.orbit,sum_append,hr]
      exact ((sum (J i)).V.directSum_domain_le (D i).V ((sum (J i)).weight.trans (D i).weight.symm) b).trans
        (add_le_add_right (full.ge.trans ((D i).V.restrictedMonodromyRank_le b z)) _)
    have hi := (hD i).monodromy_increment W z
    rw [(D i).V.restricted_rank_zero hz] at hi
    omega
  choose O ho hne ht using he
  have hne' : (⋂ i, O i).Nonempty := by
    by_contra hn
    have hu : (⋃ i, (O i)ᶜ) = univ := by rw [←compl_iInter,not_nonempty_iff_eq_empty.mp hn,compl_empty]
    obtain ⟨i,hi⟩ := dense_select (B := B) (S := fun i => (O i)ᶜ) (by rw [hu];exact dense_univ)
    obtain ⟨x,hx⟩ := hne i
    exact (closure_minimal Subset.rfl (ho i).isClosed_compl (hi x)) hx
  refine ⟨Finset.univ.image D,⋂ i, O i,isOpen_iInter_of_finite ho,hne',?_,?_⟩
  · intro U hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hD i
  rintro W hw ⟨x,hx,hx'⟩
  let i : I := ⟨L.toFinset.filter (fun U => 0 < U.V.data.p W),Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩
  have hm (U) (hu : U ∈ J i) : 0 < U.V.data.p W :=
    (Finset.mem_filter.mp (show U ∈ i.val from of_decide_eq_true (List.mem_filter.mp hu).2)).2
  have hf : (D i).V.data.p W = 0 := flat_sum W (T i) (by
    intro U hu
    obtain ⟨hu,hn⟩ := List.mem_filter.mp hu
    have hne : U ∉ i.val := by simpa using hn
    exact (le_of_not_gt (fun ht => hne (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,ht⟩))).antisymm
      (Int.natCast_nonneg _))
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),hf,ht i W hw ⟨x,hx,mem_iInter.mp hx' i⟩ hf hm⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Finitely many families of contracted members on smooth pieces -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set TopologicalSpace
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- A dense smooth open of an irreducible input, with an auxiliary
weight-zero variation represented locally by the restricted system. -/
structure FlatFamily where
  input : Subvariety B.X
  piece : SmoothPiece B input
  system : WeightedVariation piece.B.M 0
  represents : (V.pullback piece.regular).LocalHodgeRepresentation system.V

/-- The lift is the entire restriction to the piece, and its image is
dense in W. It is maximal of period dimension zero for the auxiliary
system and has the dimension of a generic period fiber. -/
def FlatFamily.Realizes {V : Variation B.M r} (F : FlatFamily (B := B) V)
    (W : Subvariety B.X) : Prop :=
  ∃ T : Subvariety F.piece.B.X, F.piece.regular.imageClosure T = W ∧
    F.piece.val ⁻¹' (W : Set B.X) = (T : Set F.piece.B.X) ∧ F.system.V.data.p T = 0 ∧
    sdim T = sdim (whole F.piece.B.X) - F.system.V.data.p (whole F.piece.B.X) ∧
    ∀ Z, T < Z → 0 < F.system.V.data.p Z

variable {Y W : Subvariety B.X}

/-- The lift is a component of a fiber of the actual period map,
in any reference marking. -/
theorem FlatFamily.Realizes.period_component {V : Variation B.M r}
    {F : FlatFamily (B := B) V} (h : F.Realizes W) :
    ∃ T : Subvariety F.piece.B.X, F.piece.regular.imageClosure T = W ∧
      sdim W = sdim F.input - F.system.V.data.p (whole F.piece.B.X) ∧
      ∀ (z x : F.piece.B.X), F.piece.val x ∈ (W : Set B.X) →
        T ∈ maximalMembers (inside {y | F.system.V.chosenPeriodMap (z := z) le_rfl y =
          F.system.V.chosenPeriodMap (z := z) le_rfl x}) := by
  obtain ⟨T, he, ht, hp, hd, hm⟩ := h
  refine ⟨T, he, ?_, fun z x hx => ?_⟩
  · rwa [← he, F.piece.regular.sdim_imageClosure_eq_of_injOn T F.piece.embedding.injective.injOn,
      ← F.piece.dimension_of_whole]
  have hT : x ∈ (T : Set F.piece.B.X) := ht.le hx
  have hf := (F.system.V.maximal_flat_iff_period_component (B := F.piece.B)
    (Y := whole F.piece.B.X) (z := z) hT).mp
      ⟨⟨le_whole T, hp⟩, fun Z hZ hz => (hm Z hz).ne' hZ.2⟩
  rwa [show (whole F.piece.B.X : Set F.piece.B.X) = univ from rfl, univ_inter] at hf

private theorem lift_weak_optimal (P : SmoothPiece B Y)
    (hW : W ∈ optima (weakDefect (B := B) V) (inside (Y : Set B.X)))
    {T : Subvariety P.B.X} (he : P.regular.imageClosure T = W) :
    T ∈ optima (weakDefect (B := P.B) (V.pullback P.regular)) (inside univ) := by
  have h (Z : Subvariety P.B.X) :
      weakDefect (B := P.B) (V.pullback P.regular) Z = weakDefect (B := B) V (P.regular.imageClosure Z) := by
    rw [weakDefect, weakDefect, V.pullback_restrictedMonodromyRank,
      P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn]
  refine ⟨subset_univ _, fun Z _ hz => ?_⟩
  rw [h T, h Z, he]
  have hle : P.regular.imageClosure Z ≤ Y := closure_minimal
    (fun _ hx => (P.range_val.subset (image_subset_range _ _ hx)).2) Y.isClosed
  exact hW.2 _ hle (he ▸ (Graph.embedding P.embedding).strictMono hz)

/-- For each irreducible input one finite list of smooth pieces and auxiliary
variations covers all its weakly optimal members. The list may contain
families on proper closed subvarieties of the input. -/
theorem finite_ranked_families {z : B.X} (hn : NeatLevel (V.monodromyGroup z)) (Y : Subvariety B.X) :
    ∃ F : Finset (FlatFamily (B := B) V), (∀ A ∈ F, A.input ≤ Y) ∧
      ∀ W ∈ optima (weakDefect (B := B) V) (inside (Y : Set B.X)), ∃ A ∈ F, A.Realizes W ∧
        ∀ x : A.piece.B.X, V.restrictedMonodromyRank A.input =
          V.restrictedMonodromyRank W + A.system.V.monodromyOrbitRank x := by
  classical
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
  | h Y ih =>
    obtain ⟨P⟩ := B.exists_smoothPiece Y
    obtain ⟨L, O, ho, hne, hr, hL⟩ := ranked_stratum (B := P.B) (V.pullback P.regular)
      (hn.pullback P.regular (Classical.arbitrary P.B.X))
    let family (U : ↥L) : FlatFamily (B := B) V := ⟨Y, P, U.val, hr U.val U.property⟩
    obtain ⟨U, hU, he⟩ := P.embedding.isInducing.isOpen_iff.mp ho
    let D := (Y : Set B.X) ∩ (P.U ∩ U)ᶜ
    have hD : IsClosed D := Y.isClosed.inter (P.isOpen.inter hU).isClosed_compl
    have hd : D ⊂ (Y : Set B.X) := by
      obtain ⟨x, hx⟩ := hne
      have h := P.range_val.subset (mem_range_self x)
      exact lt_of_le_of_ne inter_subset_left fun e => (e.ge h.2).2 ⟨h.1, he.ge hx⟩
    let J := ↥(maximalMembers (inside D))
    letI : Fintype J := (finite_maximalMembers_inside hD).fintype
    have hj (j : J) : j.val < Y := (show (j.val : Set B.X) ⊆ D from j.property.1).trans_lt hd
    choose G hG hgood using fun j : J => ih j.val (hj j)
    refine ⟨Finset.univ.image family ∪ Finset.univ.biUnion G, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
        exact le_rfl
      obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp hA
      exact (hG j A h).trans (hj j).le
    intro W hW
    by_cases h : (W : Set B.X) ⊆ D
    · obtain ⟨Z, hZ, hw⟩ := exists_maximal_inside hD h
      let j : J := ⟨Z, hZ⟩
      obtain ⟨A, hA, ht⟩ := hgood j W (optimal_restrict hW hw (hj j).le)
      exact ⟨A, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hA⟩), ht⟩
    obtain ⟨x, hx, hxD⟩ := not_subset.mp h
    have hu : x ∈ P.U ∩ U := by_contra fun ht => hxD ⟨hW.1 hx, ht⟩
    obtain ⟨y, rfl⟩ := P.range_val.ge ⟨hu.1, hW.1 hx⟩
    obtain ⟨T, hT, hy⟩ := OrbitLoss.lift_on_piece P hW.1 hx
    obtain ⟨R, hR, hflat, hsplit, hdim, hmax⟩ := hL T (lift_weak_optimal V P hW hT) ⟨y, hy, he.le hu.2⟩
    have ht : P.val ⁻¹' (W : Set B.X) = (T : Set P.B.X) := by
      rw [← hT]
      exact Graph.preimage_closure_image P.embedding T.isClosed
    refine ⟨family ⟨R,hR⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      ⟨T, hT, ht, hflat, hdim, hmax⟩, ?_⟩
    change ∀ x : P.B.X, V.restrictedMonodromyRank Y = V.restrictedMonodromyRank W + R.V.monodromyOrbitRank x
    intro x
    rw [← V.restrictedMonodromyRank_eq P.regular P.image_of_whole (Classical.arbitrary P.B.X),
      V.pullback_restrictedMonodromyRank, hT, R.V.monodromyOrbitRank_constant _ x] at hsplit
    exact hsplit

theorem finite_flat_families {z : B.X} (hn : NeatLevel (V.monodromyGroup z)) (Y : Subvariety B.X) :
    ∃ F : Finset (FlatFamily (B := B) V), (∀ A ∈ F, A.input ≤ Y) ∧
      ∀ W ∈ optima (weakDefect (B := B) V) (inside (Y : Set B.X)), ∃ A ∈ F, A.Realizes W := by
  obtain ⟨F, hF, h⟩ := finite_ranked_families (B := B) V hn Y
  refine ⟨F, hF, fun W hw => ?_⟩
  obtain ⟨A, hA, hW, _⟩ := h W hw
  exact ⟨A, hA, hW⟩

/-- The same finite-family conclusion holds for ordinary source optimality. -/
theorem finite_source_families {z : B.X} (hn : NeatLevel (V.monodromyGroup z)) (Y : Subvariety B.X) :
    ∃ F : Finset (FlatFamily (B := B) V), (∀ A ∈ F, A.input ≤ Y) ∧
      ∀ W ∈ optima V.data.e (inside (Y : Set B.X)), ∃ A ∈ F, A.Realizes W := by
  obtain ⟨F, hF, h⟩ := finite_flat_families (B := B) V hn Y
  exact ⟨F, hF, fun W hW => h W (source_optima_subset_weak (B := B) V _ hW)⟩

end
end ZilberPink.Coordinates.HorizontalDimension
