import ZilberPink.AndreOort.PeriodCoordinates
import ZilberPink.BKUJointNormal
import ZilberPink.EllipticFactorFull
import ZilberPink.HeckeSlicesFinite

/-! # Class data used in the period estimate -/

namespace ZilberPink.Legendre.HeckeExcess
open Set Coordinates TriangleCusp
noncomputable section
variable {k : ℕ}

/-- The fixed coordinates on each locus account for the difference of
orbit dimensions. Count only their distinct non-CM classes. -/
def GoodClasses (x : (power k).X) (S R : Finset (Fin k)) (r : Fin k → Fin k) : Prop :=
  (∀ i ∉ S, r i ∈ R) ∧ (∀ i ∈ S, r i = i) ∧ (R.card : ℤ) ≤ (joint k).V.pointOrbitRank x ∧
  ∀ (W : Subvariety (power k).X), x ∈ (W : Set (power k).X) →
    ∀ (P : SmoothPiece (power k) W) (a : P.B.X), ∃ F : Finset (Fin k),
      (∀ i ∈ F, ∀ u ∈ (W : Set (power k).X), parameters u i = parameters x i) ∧
      (joint k).V.data.a W ≤ ((joint k).V.pullback P.regular).monodromyOrbitRank a + ((F \ S).image r).card

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Constant elliptic classes and the monodromy orbit

On a smooth piece of a subvariety of a Legendre power, only constant
non-CM classes can contribute to the difference between the generic
orbit dimension and the monodromy orbit dimension.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine HodgeSum
noncomputable section
variable {B : ModelObj} {r s k : ℕ}

/-- The orbit dimension not seen by monodromy is subadditive.
For a redundant factor, use the lower bound from projection instead. -/
private theorem sum_bounds (V : Variation B.M r) (W : Variation B.M s)
    (hw : V.weight = W.weight) (x : B.X) :
    let U := V.directSum W hw
    W.monodromyOrbitRank x ≤ U.monodromyOrbitRank x ∧
      U.data.a (whole B.X) - U.monodromyOrbitRank x ≤
        V.data.a (whole B.X) - V.monodromyOrbitRank x + (W.data.a (whole B.X) - W.monodromyOrbitRank x) := by
  intro U
  have hb := JointCentralizer.generic_blocks V W hw x
  have hn := U.lie_algebraicMonodromy_le B.smooth x
  constructor
  · let N := lieSpace (U.rational_algebraicMonodromy x)
    have h (T) (ht : T ∈ N) :
        T ∈ parabolicSpace U.label (U.H x x) ↔
          (projRight r s).l T ∈ parabolicSpace W.label (W.H x x) ∧
          (projLeft r s).l T ∈ parabolicSpace V.label (V.H x x) := by
      conv_lhs => rw [hb T (hn ht)]
      exact (block_mem_parabolic _ _ _ _ _ _).trans and_comm
    have hl := (JointCentralizer.rank_bounds h).1
    rw [(V.monodromy_projections W x hw).2] at hl
    exact hl
  have ht := JointCentralizer.upper V W hw x hb hn
  obtain ⟨hl,hr⟩ := V.generic_projections W x hw
  rw [hl,hr,←V.domain_eq_generic_rank x,←W.domain_eq_generic_rank x] at ht
  rw [U.domain_eq_monodromy_add_centralizer x,Variation.monodromyOrbitRank,add_sub_cancel_left]
  exact ht

private def classesOf {I : Type} (u : I → ℂ) : Set (Set ℂ) :=
  (fun i => {z | PeriodMatch (u i) z}) '' {i | u i ∉ exceptional}

private theorem card_classesOf {I : Type} (u : I → ℂ) :
    (parameterClasses u).ncard = (classesOf u).ncard := by
  have he : parameterClasses u = (fun S => u ⁻¹' S) '' classesOf u := by
    rw [classesOf,image_image]
    rfl
  rw [he]
  apply InjOn.ncard_image
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ h
  exact (same_class_iff (periods id) (u i) (u j)).mpr ((same_class_iff (periods u) i j).mp h)

private def constants (f : B.X → (power k).X) : Set (Set ℂ) :=
  {S | ∃ i c, (∀ x, parameters (f x) i = c) ∧ c ∉ exceptional ∧ S = {z | PeriodMatch c z}}

private theorem constants_sub (f : B.X → (power k).X) (x : B.X) :
    constants f ⊆ classesOf (parameters (f x)) := by
  rintro _ ⟨i,c,h,hc,rfl⟩
  rw [←h x] at hc ⊢
  exact ⟨i,hc,rfl⟩

private theorem constant_of_proper {f : B.X → line.X} (hf : B.M.RegularInCharts line.M f)
    (hn : hf.imageClosure (whole B.X) ≠ whole line.X) (x y : B.X) : f y = f x := by
  let Y := hf.imageClosure (whole B.X)
  have h (t) : f t ∈ (Y : Set line.X) := subset_closure ⟨t,mem_univ _,rfl⟩
  have he : point (f x) = Y := by
    by_contra he
    have h₁ := sdim_strictMono line.smooth.1 (lt_of_le_of_ne (show point (f x) ≤ Y from singleton_subset_iff.mpr (h x)) he)
    have h₂ := sdim_strictMono line.smooth.1 (lt_of_le_of_ne (le_whole Y) hn)
    rw [line.point_dim] at h₁
    rw [show sdim (whole line.X) = 1 from sdim_whole twice] at h₂
    omega
  rw [←he] at h
  exact h y

private theorem pullback_bound {f : B.X → (power k).X} (hf : B.M.RegularInCharts (power k).M f) (x : B.X) :
    let U := (joint k).V.pullback hf
    U.data.a (whole B.X) ≤ U.monodromyOrbitRank x + (constants f).ncard := by
  induction k with
  | zero =>
    intro U
    have hr := U.period_le_monodromyOrbitRank x
    have hn : 0 ≤ U.data.p (whole B.X) := Int.natCast_nonneg _
    have ha : U.data.a (whole B.X) ≤ 0 := by
      rw [((joint 0).V.pullback_ranks hf (power 0).smooth _).2]
      exact ((joint 0).V.domain_mono (le_whole _)).trans_eq (standard_power_domain origin 0)
    omega
  | succ k ih =>
    intro U
    let g : B.X → (power k).X := fun y => (f y).fst
    let v : B.X → line.X := fun y => (f y).snd
    have hg : B.M.RegularInCharts (power k).M g := ((power k).M.regular_fst line.M).comp hf
    have hv : B.M.RegularInCharts line.M v := ((power k).M.regular_snd line.M).comp hf
    let V := standard.V.pullback hv
    let W := (joint k).V.pullback hg
    have ht : W.data.a (whole B.X) ≤ W.monodromyOrbitRank x + (constants g).ncard := ih hg
    obtain ⟨hmono,hgain⟩ : W.monodromyOrbitRank x ≤ U.monodromyOrbitRank x ∧
        U.data.a (whole B.X) - U.monodromyOrbitRank x ≤
          V.data.a (whole B.X) - V.monodromyOrbitRank x + (W.data.a (whole B.X) - W.monodromyOrbitRank x) := by
      dsimp only [U]
      rw [show TriangleCusp.joint (k+1) = _ from origin.joint_succ line standard k]
      exact sum_bounds V W (standard.weight.trans (joint k).weight.symm) x
    have hs : constants g ⊆ constants f := by
      rintro _ ⟨i,c,hi,hc,he⟩
      exact ⟨i.succ,c,hi,hc,he⟩
    have hfin : (constants f).Finite := ((toFinite _).image _).subset (constants_sub f x)
    have hc := ncard_le_ncard hs hfin
    have h₁ : V.data.a (whole B.X) ≤ 1 := by
      rw [(standard.V.pullback_ranks hv line.smooth _).2]
      exact (standard.V.domain_mono (le_whole _)).trans_eq usual_domain
    have hm := V.period_le_monodromyOrbitRank x
    by_cases hd : hv.imageClosure (whole B.X) = whole line.X
    · have hp : V.data.p (whole B.X) = 1 := by
        rw [standard.V.pullback_period hv line.smooth _,hd]
        exact usual_period
      omega
    by_cases he : constants g = constants f
    swap
    · have := ncard_lt_ncard (lt_of_le_of_ne hs he) hfin
      have : 0 ≤ V.data.p (whole B.X) := Int.natCast_nonneg _
      omega
    -- A constant slot adding no class adds no point rank anywhere.
    obtain ⟨y,_,hy⟩ := (U.domain_isGreatest (whole B.X)).1
    have hsub : classesOf (parameters (f y)) ⊆ classesOf (parameters (g y)) := by
      rintro _ ⟨i,hi,rfl⟩
      induction i using Fin.cases with
      | succ i => exact ⟨i,hi,rfl⟩
      | zero =>
        apply constants_sub g y
        rw [he]
        exact ⟨0,coord (v y),fun z => congrArg coord (constant_of_proper hv hd y z),hi,rfl⟩
    have hle : U.pointOrbitRank y ≤ W.pointOrbitRank y := by
      change (TriangleCusp.joint (k+1)).V.pointOrbitRank (f y) ≤ (joint k).V.pointOrbitRank (g y)
      rw [(ordinary_decomposition (k+1)).rank,(ordinary_decomposition k).rank,card_classesOf,card_classesOf]
      exact Int.ofNat_le.mpr (ncard_le_ncard hsub ((toFinite _).image _))
    have hu := (W.domain_isGreatest (whole B.X)).2 ⟨y,mem_univ y,rfl⟩
    omega

/-- Count the non-CM classes of the subtuple of slots constant on W.
The sample x need not have maximal point rank on W. -/
theorem class_monodromy {W : Subvariety (power k).X} (P : SmoothPiece (power k) W)
    (s : P.B.X) {x : (power k).X} (hx : x ∈ (W : Set (power k).X)) :
    (joint k).V.data.a W ≤ ((joint k).V.pullback P.regular).monodromyOrbitRank s +
      (parameterClasses (fun i : frozen W => parameters x i)).ncard := by
  have h := pullback_bound P.regular s
  dsimp only at h
  rw [((joint k).V.pullback_ranks P.regular (power k).smooth _).2,P.image_of_whole] at h
  have hc : constants P.val ⊆ classesOf (fun i : frozen W => parameters x i) := by
    rintro _ ⟨i,c,hi,hn,rfl⟩
    have he : (W : Set (power k).X) ⊆ {z | parameters z i = c} := by
      have hh := (origin.slot_regular line k i).isClosed_equalizer
        ((power k).M.regular_const line.M (origin.slot line k i (P.val s)))
      have ht : (W : Set (power k).X) ⊆ {z | origin.slot line k i z = origin.slot line k i (P.val s)} := by
        rw (occs := .pos [1]) [←P.image_of_whole]
        exact closure_minimal (by rintro _ ⟨t,_,rfl⟩; exact coord_injective ((hi t).trans (hi s).symm)) hh
      exact fun z hz => (congrArg coord (ht hz)).trans (hi s)
    rw [←he hx] at hn ⊢
    exact ⟨⟨i,c,he⟩,hn,rfl⟩
  rw [card_classesOf]
  exact h.trans (add_le_add_right (Int.ofNat_le.mpr (ncard_le_ncard hc ((toFinite _).image _))) _)

theorem exists_good_classes (x : (power k).X) :
    ∃ (S R : Finset (Fin k)) (r : Fin k → Fin k), GoodClasses x S R r ∧
      (∀ i, i ∈ S ↔ parameters x i ∈ exceptional) ∧
      ∀ i ∉ S, PeriodMatch (parameters x (r i)) (parameters x i) := by
  classical
  let u := parameters x
  let S := Finset.univ.filter (fun i => u i ∈ exceptional)
  have hs (i) : i ∈ S ↔ u i ∈ exceptional := by simp [S]
  obtain ⟨v,hv⟩ := exists_representatives u
  let R := Finset.univ.image v
  let r i := if h : i ∈ S then i else v (hv i (mt (hs i).mpr h)).choose
  have hm (i) (hi : i ∉ S) : PeriodMatch (u (r i)) (u i) := by
    simp only [r,dif_neg hi]
    exact (hv i (mt (hs i).mpr hi)).choose_spec
  refine ⟨S,R,r,⟨?_,fun i hi => dif_pos hi,?_,?_⟩,hs,hm⟩
  · intro i hi
    simp only [r,dif_neg hi]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · rw [(ordinary_decomposition k).rank]
    exact Int.ofNat_le.mpr (Finset.card_image_le.trans_eq (Finset.card_fin _))
  intro W hx P a
  let F := (toFinite (frozen W)).toFinset
  have hf (i) : i ∈ F ↔ i ∈ frozen W := (toFinite _).mem_toFinset
  refine ⟨F,?_,?_⟩
  · intro i hi y hy
    obtain ⟨c,hc⟩ := (hf i).mp hi
    exact (hc hy).trans (hc hx).symm
  let b := fun i => {z | PeriodMatch (u i) z}
  have hb : classesOf (fun i : frozen W => u i) ⊆ b '' (↑((F \ S).image r) : Set (Fin k)) := by
    rintro _ ⟨i,hi,rfl⟩
    have hn := mt (hs i).mp hi
    refine ⟨r i,Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨(hf i).mpr i.property,hn⟩,rfl⟩,?_⟩
    exact (same_class_iff (periods id) _ _).mpr (hm i hn)
  have hc := (ncard_le_ncard hb ((toFinite _).image b)).trans (ncard_image_le (toFinite _))
  rw [ncard_coe_finset,←card_classesOf] at hc
  exact (class_monodromy P a hx).trans (add_le_add_right (Int.ofNat_le.mpr hc) _)

end
end ZilberPink.Legendre.HeckeExcess
