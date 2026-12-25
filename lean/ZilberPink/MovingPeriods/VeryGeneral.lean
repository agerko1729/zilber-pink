import ZilberPink.MovingPeriods.Criterion
import ZilberPink.GeneralSections.Pairs
import ZilberPink.MovingPeriods.Projectors
import ZilberPink.MovingPeriods.Correspondence
import ZilberPink.PointBounds.Certificates
import ZilberPink.PointBounds.Pairs

/-!
# Frozen fibers at very general anchors

A witness dominating the anchor space controls the denominator.
A countable family of proper exceptional subvarieties can contain
anchors of arithmetic interest.
-/

namespace ZilberPink.Coordinates.Dominant
open Set RankSections WeightedVariation ModelConjugation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "D" => B.product B
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M
local notation "J" => WeightedVariation.V (W.externalPair (A:=B) (B:=B) W)

def rectangle (B : ModelObj) (S T : Subvariety B.X) : Set (B.product B).X :=
  {z | z.fst ∈ (S : Set B.X) ∧ z.snd ∈ (T : Set B.X)}

theorem rectangle_closed (S T : Subvariety B.X) : IsClosed (rectangle B S T) :=
  (S.isClosed.preimage (F).continuous).inter (T.isClosed.preimage (G).continuous)

variable {S T : Subvariety B.X} {u x : B.X} {Z : Subvariety (B.product B).X}

private theorem slice (hz : Secants.pair B u x ∈ (Z : Set (B.product B).X))
    (hZ : Z ∈ inside (rectangle B S T)) :
    ∃ Y ≤ T, x ∈ (Y : Set B.X) ∧ sdim Z - sdim S ≤ sdim Y ∧
      (W.V.frozenPair u).data.a Y ≤ (J).data.a Z := by
  let z := Secants.pair B u x
  let f : (D).M.RegularInCharts B.M (fun x => x.fst) := F
  let g : (D).M.RegularInCharts B.M (fun x => x.snd) := G
  letI := (D).M.noetherian
  obtain ⟨K,hK,hK'⟩ := exists_maximal_inside (f.closed_fiberIn Z u)
    (show point z ∈ inside _ from singleton_subset_iff.mpr ⟨hz,rfl⟩)
  have hk : K ≤ Z := hK.1.trans inter_subset_left
  have hfst (t : (D).X) (ht : t ∈ (K : Set (D).X)) : t.fst = u := (hK.1 ht).2
  let Y := g.imageClosure K
  have hy : Y ≤ T := closure_minimal (image_subset_iff.mpr (fun _ ht => (hZ (hk ht)).2)) T.isClosed
  have hd : sdim Y = sdim K := g.sdim_imageClosure_eq_of_injOn K (fun a ha b hb h =>
    ProjectiveModel.Product.ext ((hfst a ha).trans (hfst b hb).symm) h)
  have hle : f.imageClosure Z ≤ S := closure_minimal (image_subset_iff.mpr (fun _ ht => (hZ ht).1)) S.isClosed
  have hd' := (sdim_strictMono B.smooth.1).monotone hle
  have ht := f.fiber_dim hK
  refine ⟨Y,hy,subset_closure ⟨z,hK' rfl,rfl⟩,by omega,?_⟩
  let V := W.V.frozenPair u
  rw [← (V.pullback_ranks g B.smooth K).2]
  obtain ⟨t,ht,he⟩ := ((V.pullback g).domain_isGreatest K).1
  have h : (V.pullback g).pointOrbitRank t = (J).pointOrbitRank t := by
    change (W.V.frozenPair u).pointOrbitRank t.snd = (W.V.frozenPair t.fst).pointOrbitRank t.snd
    rw [hfst t ht]
  exact he.symm.le.trans (h.le.trans (((J).domain_isGreatest Z).2 ⟨t,hk ht,rfl⟩))

/-- A joint rank witness dominating the first input is itself optimal
in the rectangle whenever the second point is optimal in the frozen system. -/
theorem optimal_joint (ho : x ∈ optimalPoints (W.V.frozenPair u) T)
    (hz : Secants.pair B u x ∈ (Z : Set (B.product B).X))
    (hZ : Z ∈ inside (rectangle B S T))
    (hf : (F).imageClosure Z = S) (hr : (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x) :
    Z ∈ optima (J).data.e (inside (rectangle B S T)) ∧ sdim Z = sdim S := by
  have hl (K : Subvariety (B.product B).X) (hk : K ∈ inside (rectangle B S T))
      (hle : Z ≤ K) (hd : sdim S < sdim K) :
      (J).data.a Z - sdim S < (J).data.a K - sdim K := by
    obtain ⟨Y,hy,hx,hd',ht⟩ := slice W (hle hz) hk
    have hn : point x ≠ Y := ne_of_apply_ne sdim (by rw [B.point_dim]; omega)
    have hh := ho.2 Y hy (lt_of_le_of_ne (singleton_subset_iff.mpr hx) hn)
    rw [Variation.source_defect_point,Variation.source_defect_sdim,←hr] at hh
    omega
  have hd : sdim Z = sdim S := by
    have h := (F).sdim_imageClosure_le Z
    rw [hf] at h
    by_contra ne
    have hlt : sdim S < sdim Z := lt_of_le_of_ne h (Ne.symm ne)
    have ht := hl Z hZ le_rfl hlt
    omega
  refine ⟨⟨hZ,fun K hk hK => ?_⟩,hd⟩
  have hm := sdim_strictMono (D).smooth.1 hK
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim,hd]
  exact hl K hk hK.le (hd ▸ hm)

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set RankSections WeightedVariation ModelConjugation RationalAdvance GradingProjector EndHodge
open HorizontalDimension
noncomputable section
variable {B : ModelObj} {r : ℕ}

theorem point_least (V : Variation B.M r) (x : B.X)
    (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x))) :
    IsLeast {n : ℕ | ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs = n}
      (lieDenominator (B:=B) V (point x)) := by
  apply least_at_max V (show x ∈ (point x : Set B.X) from rfl) _ P
  exact V.group_of_max_orbit_smooth B.smooth rfl (V.domain_point x).symm

variable {w : ℤ} (W : WeightedVariation B.M w)
local notation "D" => B.product B
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M
local notation "J" => WeightedVariation.V (W.externalPair (A:=B) (B:=B) W)

/-- The mixed projector costs at most a fixed multiple of the
individual denominator where a joint rank witness dominates a
fully moving first input. The second input is unrestricted. -/
theorem dominant_bound (S T : Subvariety B.X) (hS : W.V.RestrictedFull (B:=B) S) :
    ∃ C : ℕ, ∀ u x : B.X, x ∈ optimalPoints (W.V.frozenPair u) T →
      ∀ Z ∈ inside (rectangle B S T), Secants.pair B u x ∈ (Z : Set (B.product B).X) →
      (F).imageClosure Z = S → (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x →
        lieDenominator (B:=B) (W.V.frozenPair u) (point x) ≤ C * lieDenominator (B:=B) W.V (point x) := by
  let L : WeightedVariation (D).M w := pullback F W
  let R : WeightedVariation (D).M w := pullback G W
  obtain ⟨C,hC⟩ := linear_bound (B:=D) L.V R.V (L.weight.trans R.weight.symm) (rectangle_closed S T)
  refine ⟨C,fun u x ho Z hZ hz hf hr => ?_⟩
  let z := Secants.pair B u x
  have hop := (optimal_joint W ho hz hZ hf hr).1
  have hw : L.V.RestrictedFull (B:=D) Z := (W.V.pullback_restrictedFull (A:=D) (B:=B) F Z).mpr (hf.symm ▸ hS)
  have h : lieDenominator (B:=D) (J) Z ≤ C * lieDenominator (B:=D) R.V Z :=
    hC Z (source_optima_subset_weak (B:=D) (J) _ hop) hw
  have hg : (J).dimPointLie z = (J).data.g Z := (J).group_of_max_orbit_smooth (D).smooth hz hr.symm
  have hg' : R.V.dimPointLie z = R.V.data.g Z := by
    have hT : point z ≤ Z := singleton_subset_iff.mpr hz
    have hh := (MovingField.right L R).increment (D).smooth hT
    have he : (L.plus R).V.data.a Z = (L.plus R).V.data.a (point z) := by
      rw [Variation.domain_point]
      exact hr
    rw [he] at hh
    have hk := R.V.domain_mono hT
    have he' : R.V.data.a (point z) = R.V.data.a Z := by omega
    rw [Variation.domain_point] at he'
    exact R.V.group_of_max_orbit_smooth (D).smooth hz he'
  let P := (W.V.frozenPair u).gradingProjector x
  let Q := W.V.gradingProjector x
  have he : lieDenominator (B:=D) (J) Z = lieDenominator (B:=B) (W.V.frozenPair u) (point x) :=
    (least_at_max (B:=D) (J) hz hg P).unique (point_least (B:=B) (W.V.frozenPair u) x P)
  have he' : lieDenominator (B:=D) R.V Z = lieDenominator (B:=B) W.V (point x) :=
    (least_at_max (B:=D) R.V hz hg' Q).unique (point_least (B:=B) W.V x Q)
  rwa [he,he'] at h

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set RankSections WeightedVariation ModelConjugation RationalAdvance
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "D" => B.product B
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M
local notation "J" => WeightedVariation.V (W.externalPair (A:=B) (B:=B) W)

private theorem generic_witness (S T : Subvariety B.X) :
    ∃ E : Set (Subvariety B.X), E.Countable ∧ (∀ Y ∈ E, Y < S) ∧
      ∀ u ∈ (S : Set B.X) \ locus E, ∀ x ∈ (T : Set B.X),
        ∃ Z ∈ inside (rectangle B S T), Secants.pair B u x ∈ (Z : Set (B.product B).X) ∧
          (F).imageClosure Z = S ∧ (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x := by
  letI := (D).M.noetherian
  let cut := fun Z : Subvariety (D).X => (Z : Set (D).X) ∩ rectangle B S T
  have hc (Z) : IsClosed (cut Z) := Z.isClosed.inter (rectangle_closed S T)
  let R := ⋃ H ∈ (J).data.special, maximalMembers (inside (cut H))
  have hr : R.Countable :=
    ((J).countable_special_smooth (D).smooth ((J).closedTransported (D).smooth)).biUnion
      fun H _ => (finite_maximalMembers_inside (hc H)).countable
  let E := (F).imageClosure '' R ∩ {Y | Y < S}
  refine ⟨E,(hr.image _).mono inter_subset_left,fun _ hy => hy.2,fun u hu x hx => ?_⟩
  let z := Secants.pair B u x
  obtain ⟨H,hH,hz,hm⟩ := (J).exists_special_above (D).smooth.1 (point z)
  obtain ⟨Z,hZ,hi⟩ := exists_maximal_inside (hc H)
    (show point z ∈ inside _ from singleton_subset_iff.mpr ⟨hz rfl,hu.1,hx⟩)
  have hrect : Z ∈ inside (rectangle B S T) := hZ.1.trans inter_subset_right
  refine ⟨Z,hrect,hi rfl,?_,?_⟩
  · have hle : (F).imageClosure Z ≤ S :=
      closure_minimal (image_subset_iff.mpr (fun _ ht => (hrect ht).1)) S.isClosed
    by_contra hn
    exact hu.2 (mem_iUnion₂.mpr ⟨_,⟨⟨Z,mem_iUnion₂.mpr ⟨H,hH,hZ⟩,rfl⟩,lt_of_le_of_ne hle hn⟩,
      subset_closure ⟨z,hi rfl,rfl⟩⟩)
  change (J).data.a Z = (J).pointOrbitRank z
  rw [←(J).domain_point z]
  exact le_antisymm (((J).domain_mono (hZ.1.trans inter_subset_left)).trans_eq
    ((J).domain_eq_smooth (D).smooth hz hm.symm).symm) ((J).domain_mono hi)

private theorem anchor_rank {S : Subvariety B.X} {u x : B.X} {Z : Subvariety (D).X}
    (hz : Secants.pair B u x ∈ (Z : Set (D).X)) (hs : (F).imageClosure Z = S)
    (hr : (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x) :
    W.V.pointOrbitRank u = W.V.data.a S := by
  let L : WeightedVariation (D).M w := pullback F W
  let R : WeightedVariation (D).M w := pullback G W
  let z := Secants.pair B u x
  have hi : point z ≤ Z := singleton_subset_iff.mpr hz
  have h := (MovingField.left L R).increment (D).smooth hi
  have he : (L.plus R).V.data.a Z = (L.plus R).V.data.a (point z) := by
    rw [Variation.domain_point]
    exact hr
  rw [he] at h
  have h' := L.V.domain_mono hi
  have h₁ : L.V.data.a (point z) = L.V.data.a Z := by omega
  rw [Variation.domain_point] at h₁
  exact h₁.trans ((W.V.pullback_ranks F B.smooth Z).2.trans (congrArg W.V.data.a hs))

/-- Off one countable union of proper subvarieties of the first input,
the mixed projector bound holds at every frozen optimum of the second. -/
theorem generic_bound (S T : Subvariety B.X) (hS : W.V.RestrictedFull (B:=B) S) :
    ∃ (C : ℕ) (E : Set (Subvariety B.X)), E.Countable ∧ (∀ Y ∈ E, Y < S) ∧
      ((S : Set B.X) \ locus E).Nonempty ∧
      ∀ u ∈ (S : Set B.X) \ locus E, W.V.pointOrbitRank u = W.V.data.a S ∧
        ∀ x ∈ optimalPoints (W.V.frozenPair u) T,
          lieDenominator (B:=B) (W.V.frozenPair u) (point x) ≤ C * lieDenominator (B:=B) W.V (point x) := by
  obtain ⟨C,hC⟩ := dominant_bound W S T hS
  obtain ⟨E,hE,hp,he⟩ := generic_witness W S T
  have hne : ((S : Set B.X) \ locus E).Nonempty := by
    apply Set.not_subset.mp
    intro h
    obtain ⟨Y,hy,hle⟩ := covered_by_one B hE h
    exact (hp Y hy).not_ge hle
  refine ⟨C,E,hE,hp,hne,fun u hu => ⟨?_,fun x hx => ?_⟩⟩
  · obtain ⟨t,ht⟩ := T.isIrreducible.1
    obtain ⟨Z,_,hz,hf,hr⟩ := he u hu t ht
    exact anchor_rank W hz hf hr
  obtain ⟨Z,hZ,hz,hf,hr⟩ := he u hu x (hx.1 rfl)
  exact hC u x hx Z hZ hz hf hr

theorem generic_finite (S : Subvariety B.X) (hS : W.V.RestrictedFull (B:=B) S) :
    ∃ E : Set (Subvariety B.X), E.Countable ∧ (∀ Y ∈ E, Y < S) ∧
      ((S : Set B.X) \ locus E).Nonempty ∧ ∀ u ∈ (S : Set B.X) \ locus E,
        {x ∈ optimalPoints (W.V.frozenPair u) S | W.V.pointOrbitRank x = W.V.pointOrbitRank u}.Finite := by
  obtain ⟨C,E,hE,hp,hne,he⟩ := generic_bound W S S hS
  refine ⟨E,hE,hp,hne,fun u hu => ?_⟩
  have hi : Function.Injective (fun x : B.X => point x) := fun _ _ eq =>
    singleton_injective (congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) eq)
  have h := finite_optima_denominator (W.V.frozenPair u) S.isClosed (C * lieDenominator W.V S)
  refine (h.preimage hi.injOn).subset fun x hx => ⟨hx.1,?_⟩
  obtain ⟨hr,hb⟩ := he u hu
  have hg := W.V.group_of_max_orbit_smooth B.smooth (hx.1.1 rfl) (hx.2.trans hr)
  let P := W.V.gradingProjector x
  have hd := (point_least W.V x P).unique (least_at_max W.V (hx.1.1 rfl) hg P)
  exact (hb x hx.1).trans_eq (congrArg (C * ·) hd)

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set RankSections WeightedVariation RationalAdvance ConjugateCount
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {z u x : B.X}
  {T : Subvariety B.X}
local notation "Y" => whole B.X

private theorem unlinked (hx : x ∈ optimalPoints (W.V.frozenPair u) T)
    (he : (W.V.frozenPair u).pointOrbitRank x = W.V.pointOrbitRank u + W.V.pointOrbitRank x) :
    x ∈ optimalPoints W.V T := by
  refine ⟨hx.1,fun Z hZ hlt => ?_⟩
  have h := hx.2 Z hZ hlt
  rw [Variation.source_defect_point,Variation.source_defect_sdim,he] at h
  rw [Variation.source_defect_point,Variation.source_defect_sdim]
  let U := (W.freeze u).V
  have hr : U.data.a Z = W.V.pointOrbitRank u := by
    obtain ⟨y,_,hy⟩ := (U.domain_isGreatest Z).1
    exact hy.symm
  have hs : (W.V.frozenPair u).data.a Z ≤ U.data.a Z + W.V.data.a Z :=
    U.directSum_domain_le W.V rfl Z
  omega

theorem simple_alternative (h : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (mon W.V z)) (hu : W.V.pointOrbitRank u = W.V.data.a Y)
    (hx : x ∈ optimalPoints (W.V.frozenPair u) T) :
    W.V.pointOrbitRank x = W.V.data.a Y ∨ x ∈ optimalPoints W.V T := by
  let U := W.freeze x
  have he := PairLoss.simple_increment (B:=B) W U h hs hu
  change (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank x = 0 ∨
    (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank x = W.V.data.a Y at he
  rcases he with he|he
  · have ht := (MovingField.left W U).orbit_le (point u)
    rw [Variation.domain_point,Variation.domain_point] at ht
    change W.V.pointOrbitRank u ≤ (W.V.frozenPair u).pointOrbitRank x at ht
    have hl := (W.V.domain_isGreatest Y).2 ⟨x,mem_univ x,rfl⟩
    exact .inl (by omega)
  exact .inr (unlinked W hx (by omega))

theorem restricted_whole (h : W.V.FullMonodromyLie B.smooth z) : W.V.RestrictedFull (B:=B) Y := by
  have hi : B.M.regular_id.imageClosure Y = Y := by
    apply SetLike.coe_injective
    change closure (id '' univ) = univ
    simp
  exact (W.V.restrictedFull_iff B.M.regular_id hi z).mpr h

/-- For a rationally simple fully moving system and a fixed input,
a very general frozen anchor incurs no increase in the degree exponent. -/
theorem simple_degree (h : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (mon W.V z)) (hT : DegreeEstimate W.V T) :
    ∃ E : Set (Subvariety B.X), E.Countable ∧ (∀ Z ∈ E, Z < Y) ∧ (locus E)ᶜ.Nonempty ∧
      ∀ u ∉ locus E, DegreeEstimate (W.V.frozenPair u) T := by
  obtain ⟨C,E,hE,hp,⟨v,_,hv⟩,he⟩ := generic_bound W Y T (restricted_whole W h)
  refine ⟨E,hE,hp,⟨v,hv⟩,fun u hu S => ?_⟩
  obtain ⟨A,k,hk⟩ := hT S
  let M := lieDenominator W.V Y
  refine ⟨C * max M A, k, fun x hx j hj hd => ?_⟩
  obtain ⟨hr,hb⟩ := he u ⟨mem_univ _,hu⟩
  rw [mul_assoc]
  refine (hb x hx).trans (Nat.mul_le_mul_left C ?_)
  rcases simple_alternative W h hs hr hx with hx'|hx'
  · have hg := W.V.group_of_max_orbit_smooth B.smooth (mem_univ x) hx'
    let P := W.V.gradingProjector x
    have ht := (point_least W.V x P).unique (least_at_max W.V (mem_univ x) hg P)
    rw [ht]
    exact (le_max_left M A).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (hk x hx' j hj hd).trans (Nat.mul_le_mul_right _ (le_max_right ..))


/-- This gives the conjugation test on the whole reciprocal set. -/
theorem generic_transport (U : WeightedVariation B.M 0) (h : U.V.FullMonodromyLie B.smooth z)
    (hd : 0 < sdim Y) :
    ∃ E : Set (Subvariety B.X), E.Countable ∧ (∀ Z ∈ E, Z < Y) ∧ (locus E)ᶜ.Nonempty ∧
      ∀ u ∉ locus E, (FrozenOne.reciprocal (B:=B) U u).Finite ∧
        TransportFrom (U.V.frozenPair u) Y (FrozenOne.reciprocal (B:=B) U u) := by
  obtain ⟨E,hE,hp,⟨v,_,hv⟩,he⟩ := generic_finite U Y (restricted_whole U h)
  refine ⟨E,hE,hp,⟨v,hv⟩,fun u hu => ?_⟩
  have hf : (FrozenOne.reciprocal (B:=B) U u).Finite :=
    (he u ⟨mem_univ _,hu⟩).subset fun x hx => ⟨hx.1,hx.2.2.2⟩
  obtain ⟨S,hS⟩ := B.parameters_closed hf.isClosed
  refine ⟨hf,S,fun σ hσ s hs x hx _ => ?_⟩
  have hy := (hS σ hσ s hs).le (mem_image_of_mem _ hx)
  have hn : point (s x) ≠ Y := ne_of_apply_ne sdim ((B.point_dim _).trans_lt hd).ne
  exact hy.1.2 Y Subset.rfl (lt_of_le_of_ne hy.1.1 hn)

end
end ZilberPink.Coordinates.Dominant
