import ZilberPink.BKUJointGain
import ZilberPink.CMFilling

/-!
# Arithmetic descent by local comparison
-/

/-!
## Descent through correspondences over the complex numbers

The projection to the original base must be dominant. On the
correspondence the joint system adds no orbit dimensions beyond
the other factor. Neither the correspondence nor its projection
to the other factor has to be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace Variation

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety (A.product B).X} {x : A.X} {y : B.X}

/-- The error in transferring orbit gain is bounded by the orbit
dimension not accounted for by monodromy on the original base. -/
theorem gain_le_of_correspondence
    (hx : (⟨x,y⟩ : (A.product B).X) ∈ (Y : Set (A.product B).X))
    (hf : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (hr : (V.productSum W hw).data.a Y ≤ W.data.a ((A.M.regular_snd B.M).imageClosure Y)) :
    V.envelopeGain ha (point x) ≤ W.envelopeGain hb (point y) +
      (V.data.a (whole A.X) - V.restrictedMonodromyRank (whole A.X)) := by
  let C := A.product B
  let hc : C.M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  let a : C.X := ⟨x,y⟩
  let E := hc.envelope Y
  let Z := point a
  let f : C.M.RegularInCharts A.M (fun t : C.X => t.fst) := A.M.regular_fst B.M
  let g : C.M.RegularInCharts B.M (fun t : C.X => t.snd) := A.M.regular_snd B.M
  let J : Variation C.M (s+r) := V.productSum W hw
  let U := V.pullback f
  let T := W.pullback g
  let k := V.data.a (whole A.X) - V.restrictedMonodromyRank (whole A.X)
  have hm : U.restrictedMonodromyRank Y = V.restrictedMonodromyRank (whole A.X) :=
    (V.pullback_restrictedMonodromyRank f Y).trans (congrArg V.restrictedMonodromyRank hf)
  have hl : U.data.a E ≤ V.data.a (whole A.X) :=
    (V.pullback_ranks f A.smooth E).2.trans_le (V.domain_mono (le_whole _))
  have hd : J.data.a E - T.data.a E ≤ k := by
    have h : J.data.a E - J.data.a Y ≤ T.data.a E - T.data.a Y +
        (U.data.a E - U.restrictedMonodromyRank Y) := T.directSum_envelope_gain U hw hc Y
    have hY : J.data.a Y ≤ T.data.a Y := hr.trans_eq (W.pullback_ranks g B.smooth Y).2.symm
    omega
  have hz : hc.envelope Z ≤ E :=
    hc.envelope_le (hc.envelope_defined Y) (singleton_subset_iff.mpr (hc.le_envelope Y hx))
  have ht : J.LocalHodgeRepresentation T := (T.directSum_quotient_left U hw).representation
  have hu : J.LocalHodgeRepresentation U := (T.directSum_quotient_right U hw).representation
  have he : U.envelopeGain hc Z ≤ T.envelopeGain hc Z + k := by
    have h := hu.gain_le_of_representation hc Z
    have hi := ht.increment C.smooth hz
    have hj := ht.orbit_le Z
    unfold envelopeGain at *
    omega
  have hleft (σ) (t : C.X) : (hc.act σ t).fst = ha.act σ t.fst :=
    congrArg (fun t : C.X => t.fst) (A.M.act_segre B.M ha hb σ t)
  have hright (σ) (t : C.X) : (hc.act σ t).snd = hb.act σ t.snd :=
    congrArg (fun t : C.X => t.snd) (A.M.act_segre B.M ha hb σ t)
  unfold envelopeGain Z at he
  rw [domain_point,domain_point,V.point_envelope_pullback ha hc f hleft a,
    W.point_envelope_pullback hb hc g hright a] at he
  unfold envelopeGain
  rw [domain_point,domain_point]
  exact he

include ha hb in
/-- Only the projection to A is required to be dominant. The
monodromy condition is imposed on V, not on W. -/
theorem envelope_of_correspondence (hV : V.OrbitFromMonodromy) (hW : W.ArithmeticSpecials)
    (hx : (⟨x,y⟩ : (A.product B).X) ∈ (Y : Set (A.product B).X))
    (hf : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (hr : (V.productSum W hw).data.a Y ≤ W.data.a ((A.M.regular_snd B.M).imageClosure Y)) :
    V.data.a (ha.envelope (point x)) = V.pointOrbitRank x := by
  have h := V.gain_le_of_correspondence W hw ha hb hx hf hr
  have hi : A.M.regular_id.imageClosure (whole A.X) = whole A.X := by
    apply SetLike.coe_injective
    change closure (id '' univ) = univ
    simp
  have hm : V.restrictedMonodromyRank (whole A.X) = V.data.a (whole A.X) :=
    (V.restrictedMonodromyRank_eq A.M.regular_id hi x).trans (hV.at_point x)
  have hk := V.envelopeGain_nonneg ha (point x)
  unfold envelopeGain at h hk
  rw [hm,hW.domain_envelope hb,domain_point] at h
  rw [domain_point] at hk
  omega

include hw ha hb in
/-- The regular map can have arbitrary complex coefficients. -/
theorem arithmetic_specials_of_complex_pullback {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hV : V.OrbitFromMonodromy) (hW : W.ArithmeticSpecials)
    (h : (W.pullback hf).LocalHodgeRepresentation V) : V.ArithmeticSpecials := by
  let C := A.product B
  let g : A.X → C.X := fun x => ⟨x,f x⟩
  let hg : A.M.RegularInCharts C.M g := A.M.regular_id.segreMk hf
  let Y := hg.imageClosure (whole A.X)
  have hy (x : A.X) : g x ∈ (Y : Set C.X) := subset_closure ⟨x,mem_univ _,rfl⟩
  have hd : (A.M.regular_fst B.M).imageClosure Y = whole A.X :=
    le_antisymm (le_whole _) (fun x _ => subset_closure ⟨g x,hy x,rfl⟩)
  have hle : hf.imageClosure (whole A.X) ≤ (A.M.regular_snd B.M).imageClosure Y := by
    apply closure_mono
    rintro _ ⟨x,_,rfl⟩
    exact ⟨g x,hy x,rfl⟩
  let J : Variation C.M (s+r) := V.productSum W hw
  let U : WeightedVariation A.M V.weight := ⟨s,W.pullback hf,hw⟩
  let T : WeightedVariation A.M V.weight := ⟨r,V,rfl⟩
  have hj : (W.pullback hf).LocalHodgeRepresentation (J.pullback hg) :=
    WeightedVariation.representation_pair (U:=U) (W:=T) (.refl _) h
  have hk := hj.orbit_le (whole A.X)
  rw [(J.pullback_ranks hg C.smooth _).2,(W.pullback_ranks hf B.smooth _).2] at hk
  apply (arithmeticSpecials_iff_point_envelope ha).mpr
  intro x
  exact (V.envelope_of_correspondence W hw ha hb hV hW (hy x) hd (hk.trans (W.domain_mono hle))).symm

variable {V} {T : Variation A.M s}

/-- Centralizing directions of the joint system project to
centralizing directions of the factors. Independence is not needed. -/
theorem OrbitFromMonodromy.directSum (hV : V.OrbitFromMonodromy) (hT : T.OrbitFromMonodromy)
    (hw : V.weight = T.weight) : (V.directSum T hw).OrbitFromMonodromy := by
  let U := V.directSum T hw
  let x := Classical.arbitrary A.X
  let c := Filtered.rank (parabolicSpace U.label (U.H x x))
    (lieSpace (U.rational_genericGroup A.smooth x) ⊓ U.monodromyCentralizer x)
  have h : c ≤ V.data.a (whole A.X) - V.monodromyOrbitRank x +
      (T.data.a (whole A.X) - T.monodromyOrbitRank x) := by
    obtain ⟨hl,hr⟩ := V.generic_projections T x hw
    rw [V.domain_eq_generic_rank x,T.domain_eq_generic_rank x,←hl,←hr]
    exact JointCentralizer.upper V T hw x (JointCentralizer.generic_blocks V T hw x)
      (U.lie_algebraicMonodromy_le A.smooth x)
  rw [hV.at_point x,hT.at_point x] at h
  have hn : 0 ≤ c := Filtered.rank_nonneg _ _
  have hm : U.data.a (whole A.X) = U.monodromyOrbitRank x + c := U.domain_eq_monodromy_add_centralizer x
  exact ⟨x,show U.monodromyOrbitRank x = U.data.a (whole A.X) by omega⟩

end Variation
namespace WeightedVariation

theorem sum_orbitFromMonodromy {B : ModelObj} {w : ℤ} (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, U.V.OrbitFromMonodromy) : (sum L).V.OrbitFromMonodromy := by
  induction L with
  | nil =>
    let V := (empty B.M w).V
    obtain ⟨x,_,he⟩ := (V.domain_isGreatest (whole B.X)).1
    have hp : V.pointOrbitRank x = 0 := by
      apply Filtered.rank_eq_zero_of_le
      intro T _
      rw [Subsingleton.elim (α:=Mat 0) T 0]
      exact Submodule.zero_mem _
    apply V.orbitFromMonodromy_of_filling
    rw [←he,hp]
    exact Int.natCast_nonneg _
  | cons U L ih =>
    exact (h U (List.mem_cons_self ..)).directSum (ih fun T ht => h T (List.mem_cons_of_mem _ ht))
      (U.weight.trans (sum L).weight.symm)

end WeightedVariation

end
end ZilberPink.Coordinates

/-!
## Descent by local analytic matching

The local lifts can vary from plot to plot. The joint system
supplies a countable family of special subvarieties containing
all matching pairs. One of them contains each lifted chart germ.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set Filter Function
open scoped Topology
noncomputable section

variable {A B : ModelObj} {w : ℤ}

/-- Each analytic plot can be matched near its center by one
analytic plot in the other base. -/
def PlotMatch (V : WeightedVariation A.M w) (W : WeightedVariation B.M w) : Prop :=
  ∀ (x : A.X) (d : ℕ) (f : Vec d → A.X), A.M.Plot f → f 0 = x →
    ∃ g : Vec d → B.X, B.M.Plot g ∧ ∀ᶠ t in 𝓝 0, V.OrbitMatch W (f t) (g t)

variable {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

/-- A lift of a full chart lies locally in an algebraic
correspondence dominating the original base. -/
theorem PlotMatch.exists_dominant (h : V.PlotMatch W) (x : A.X) :
    ∃ (y : B.X) (Y : Subvariety (A.product B).X),
      (⟨x,y⟩ : (A.product B).X) ∈ (Y : Set (A.product B).X) ∧
      (A.M.regular_fst B.M).imageClosure Y = whole A.X ∧
      (V.V.productSum W.V (W.weight.trans V.weight.symm)).data.a Y ≤
        W.V.data.a ((A.M.regular_snd B.M).imageClosure Y) := by
  obtain ⟨L⟩ := A.smooth.2.exists_local_plot x
  obtain ⟨g,hg,hm⟩ := h x _ L.g L.plot L.center
  let C := A.product B
  let p := fun t => (⟨L.g t,g t⟩ : C.X)
  have hp : C.M.Plot p := by
    obtain ⟨i,hi,ha⟩ := L.plot
    obtain ⟨j,hj,hb⟩ := hg
    refine ⟨Segre.index i j,(hi.and hj).mono fun _ ht => (A.M.segre_nonzero_iff B.M).mpr ht,?_⟩
    exact (Segre.analyticAt_tensor ha hb).congr (.of_forall fun t => (A.M.segre_chart B.M (p t) i j).symm)
  let U : WeightedVariation C.M w := pullback (A.M.regular_fst B.M) V
  let T : WeightedVariation C.M w := pullback (A.M.regular_snd B.M) W
  let J := (V.externalPair W).V
  let S := {Y ∈ J.data.special | J.data.a Y ≤ T.V.data.a Y}
  have hs : S.Countable := (J.countable_special_smooth C.smooth (J.closedTransported C.smooth)).mono
    (fun _ k => k.1)
  have hc : ∀ᶠ t in 𝓝 0, ∃ Y ∈ S, p t ∈ (Y : Set C.X) := by
    filter_upwards [hm] with t ht
    have hb := J.data_bounds C.smooth
    obtain ⟨Y,hY,hle,he⟩ := Data.exists_special hb (ZilberPink.point (p t))
    refine ⟨Y,⟨hY,?_⟩,hle rfl⟩
    have hj : J.pointOrbitRank (p t) = T.V.pointOrbitRank (p t) := ht
    rw [←hb.domain_eq hle he.symm,Variation.domain_point,hj,←Variation.domain_point]
    exact T.V.domain_mono hle
  obtain ⟨Y,hY,he⟩ := ReturnLocus.plot_in_one (B:=C) hp hs hc
  have hc₀ : p 0 = ⟨x,g 0⟩ := ProjectiveModel.Product.ext L.center rfl
  refine ⟨g 0,Y,hc₀ ▸ he.self_of_nhds,?_,?_⟩
  · let Z := (A.M.regular_fst B.M).imageClosure Y
    have hz : A.M.Near x (· ∈ (Z : Set A.X)) :=
      L.near_of_eventually (he.mono fun t ht => subset_closure ⟨p t,ht,rfl⟩)
    refine le_antisymm (le_whole Z) fun u _ => ?_
    by_contra hn
    obtain ⟨_,h₁,h₂⟩ := A.M.exists_in_open_near Z.isClosed.isOpen_compl ⟨u,hn⟩ hz
    exact h₁ h₂
  have hr : J.LocalHodgeRepresentation (T.plus U).V :=
    representation_pair (MovingField.right U T) (MovingField.left U T)
  exact ((hr.orbit_le Y).trans hY.2).trans_eq (W.V.pullback_ranks (A.M.regular_snd B.M) B.smooth Y).2

/-- Local analytic matching suffices for arithmetic descent when
monodromy accounts for the orbit dimension on the original base. -/
theorem PlotMatch.arithmeticSpecials (h : V.PlotMatch W)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (hV : V.V.OrbitFromMonodromy) (hW : W.V.ArithmeticSpecials) : V.V.ArithmeticSpecials := by
  apply (Variation.arithmeticSpecials_iff_point_envelope ha).mpr
  intro x
  obtain ⟨y,Y,hx,hf,hr⟩ := h.exists_dominant x
  exact (V.V.envelope_of_correspondence W.V (W.weight.trans V.weight.symm) ha hb hV hW hx hf hr).symm

end
end ZilberPink.Coordinates.WeightedVariation
