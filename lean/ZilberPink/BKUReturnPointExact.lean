import ZilberPink.BKUReturnPointClass
import ZilberPink.AffinePowerPeriod
import ZilberPink.BKUReturnPointBasis
import ZilberPink.IrredFactorsShort

/-!
# Exact point excess one on independent lists

The list length is the orbit dimension even on the arithmetic
input. Only points at the first strict threshold are tested.
-/

/-!
## Testing arithmetic subvarieties of filling sums

Moving every source to its own factor of a product makes the
joint period dimension fill the joint domain. The arithmetic
input in that product is the closure of the image of the
original base.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation Function
noncomputable section
variable {B A : ModelObj} {w : ℤ}

def Fills (U : WeightedVariation B.M w) : Prop := U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X)

def FillsOne (U : WeightedVariation B.M w) : Prop := Fills U ∧ U.V.data.a (whole B.X) ≤ 1

theorem FillsOne.pullback {U : WeightedVariation A.M w} (h : FillsOne U)
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) (hd : DenseRange f) : FillsOne (pullback hf U) := by
  change (U.V.pullback hf).data.a _ ≤ (U.V.pullback hf).data.p _ ∧ (U.V.pullback hf).data.a _ ≤ 1
  rw [(U.V.pullback_ranks hf A.smooth _).2,U.V.pullback_period hf A.smooth,hf.imageClosure_whole hd]
  exact h

theorem Fills.product {V : WeightedVariation A.M w} {W : WeightedVariation B.M w} (ha : Fills V) (hb : Fills W) :
    Fills (B := A.product B) ((pullback (A.M.regular_snd B.M) W).plus (pullback (A.M.regular_fst B.M) V)) := by
  let hw := W.weight.trans V.weight.symm
  have hd := V.V.productSum_domain_le W.V hw (whole (A.product B).X)
  have hp := V.V.productSum_period W.V hw
  exact hd.trans ((add_le_add ((V.V.domain_mono (le_whole _)).trans ha)
    ((W.V.domain_mono (le_whole _)).trans hb)).trans_eq hp.symm)

theorem exists_filling_graph (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, Origin hb U) :
    ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (K : List (WeightedVariation A.M w)),
      (∀ U ∈ K, FillsOne U) ∧ Fills (sum K) ∧ K.length = L.length ∧
      ∃ (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f), Injective f ∧
        (∀ σ x, f (hb.act σ x) = ha.act σ (f x)) ∧ sum L = pullback hf (sum K) := by
  induction L with
  | nil =>
    have h : Fills (empty B.M w) := by
      obtain ⟨x,_,hx⟩ := ((empty B.M w).V.domain_isGreatest (whole B.X)).1
      have hr : (empty B.M w).V.pointOrbitRank x = 0 := by
        apply Filtered.rank_eq_zero_of_le
        intro T _
        rw [Subsingleton.elim (α := Mat 0) T 0]
        exact Submodule.zero_mem _
      exact (hx.symm.trans hr).le
    exact ⟨B,hb,[],by simp,h,rfl,id,B.M.regular_id,injective_id,fun _ _ => rfl,rfl⟩
  | cons U L ih =>
    obtain ⟨A,ha,K,hK,hp,hlen,f,hf,hi,he,hl⟩ := ih fun T h => hL T (List.mem_cons_of_mem _ h)
    obtain ⟨D,hd,V,hv,hv',g,hg,he',rfl⟩ := hL U (List.mem_cons_self ..)
    let C := A.product D
    let hc : C.M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre D.M ha hd
    let p := A.M.regular_fst D.M
    let q := A.M.regular_snd D.M
    let J : List (WeightedVariation C.M w) := pullback q V :: K.map (pullback p)
    have hJ : sum J = (pullback q V).plus (pullback p (sum K)) := by rw [pullback_sum];rfl
    refine ⟨C,hc,J,?_,?_,?_,fun x => ⟨f x,g x⟩,hf.segreMk hg,?_,?_,?_⟩
    · intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · have hs : Surjective (fun x : C.X => x.snd) := fun x => ⟨⟨Classical.arbitrary _,x⟩,rfl⟩
        exact FillsOne.pullback (B := C) ⟨hv,hv'⟩ q hs.denseRange
      obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hT
      have hs : Surjective (fun x : C.X => x.fst) := fun x => ⟨⟨x,Classical.arbitrary _⟩,rfl⟩
      exact (hK W hW).pullback (B := C) p hs.denseRange
    · rw [hJ]
      exact hp.product hv
    · simp only [J,List.length_cons,List.length_map,hlen]
    · exact fun _ _ heq => hi (congrArg ProjectiveModel.Product.fst heq)
    · exact fun σ x => (ProjectiveModel.Product.ext (he σ x) (he' σ x)).trans (A.M.act_segre D.M ha hd σ _).symm
    rw [hJ,WeightedVariation.sum,hl]
    rfl

theorem exists_filling_list (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, Origin hb U) :
    ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (K : List (WeightedVariation A.M w)),
      (∀ U ∈ K, FillsOne U) ∧ Fills (sum K) ∧ PairDrop.ArithmeticPullback (sum K) ha hb (sum L) := by
  obtain ⟨A,ha,K,hK,hp,_,f,hf,_,he,hl⟩ := exists_filling_graph hb L hL
  exact ⟨A,ha,K,hK,hp,f,hf,he,hl⟩

def FillingPointTest : Prop :=
  ∀ (B : ModelObj) (_ : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M 0)),
    (∀ U ∈ L, FillsOne U) → Fills (sum L) → ∀ Y : Subvariety B.X,
      Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) → (sum L).V.BoundsArithmeticPoints Y

theorem jointTest_iff_filling_points : JointTest ↔ FillingPointTest := by
  constructor
  · intro h A ha L hL _ Y _
    exact (Variation.boundsDrops_of_finite
      (finite_of_joint ha (h A ha _ L (fun U hu => .inl (hL U hu).2)) _ Y.isClosed)).arithmeticPoints
  intro h
  apply jointTest_iff_origin_points.mpr
  rintro B hb _ ⟨L,hL,rfl⟩
  obtain ⟨A,ha,K,hK,hp,f,hf,he,hl⟩ := exists_filling_list hb L hL
  rw [hl]
  have ht := hf.imageClosure_defined hb ha he (Y := whole B.X) B.M.definedOverAlgebraics_univ
  exact (h A ha K hK hp _ ht).pullback hf hb ha he

end
end ZilberPink.Coordinates.RankOneProducts

/-! ## From short lists to exact point excess -/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation Function
noncomputable section
variable {B : ModelObj}

def ExactPoints (L : List (WeightedVariation B.M 0)) (Y : Subvariety B.X) : Set B.X :=
  {x ∈ (Y : Set B.X) | B.M.AlgebraicPoint x ∧ (sum L).V.pointOrbitRank x + sdim Y + 1 = (L.length : ℤ)}

def ShortPointTest : Prop :=
  ∀ (B : ModelObj) (_ : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M 0)),
    (∀ U ∈ L, FillsOne U) → Fills (sum L) → ∀ Y : Subvariety B.X,
      Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      0 < sdim Y → sdim Y < (L.length : ℤ) → (L.length : ℤ) ≤ 2 * (sdim Y + 1) →
      (sum L).V.data.a Y = (L.length : ℤ) → ¬(Y : Set B.X) ⊆ closure (ExactPoints L Y)

theorem FillingPointTest.short (h : FillingPointTest) : ShortPointTest := by
  intro B hb L hL hp Y hY _ _ _ hr
  obtain ⟨D,hD,hn,hd⟩ := h B hb L hL hp Y hY
  refine fun he => hn (he.trans (closure_minimal ?_ hD))
  rintro x ⟨hx,ha,he⟩
  exact hd x hx ((hb.singleton_iff_algebraicPoint x).mpr ha) (by rw [Variation.source_defect_sdim,hr]; omega)

variable {hb : B.M.StableOverAlgebraics} {Y : Subvariety B.X}
    (h : ShortPointTest) (L : List (WeightedVariation B.M 0))
    (hL : ∀ U ∈ L, Origin hb U) (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hs : (L.length : ℤ) ≤ 2 * (sdim Y + 1))
    (hr : (sum L).V.data.a Y = (L.length : ℤ))

include h hL hY hs hr in
theorem ShortPointTest.exact_origin : ¬ (Y : Set B.X) ⊆ closure (ExactPoints L Y) := by
  intro hd
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨z,hz,_,heq⟩ := (mem_closure_iff_frequently.mp (hd hx)).exists
  have h₀ : 0 ≤ (sum L).V.pointOrbitRank z := Filtered.rank_nonneg _ _
  have hl : point z ≤ Y := singleton_subset_iff.mpr hz
  have h₁ : 0 < sdim Y := by
    rcases hl.eq_or_lt with he | ht
    · rw [←he,Variation.domain_point] at hr
      rw [←he,B.point_dim] at heq
      omega
    have hh := sdim_strictMono B.smooth.1 ht
    rwa [B.point_dim] at hh
  obtain ⟨A,ha,K,hK,hp,hk,f,hf,hi,he,hu⟩ := exists_filling_graph hb L hL
  let Z := hf.imageClosure Y
  have hy : sdim Z = sdim Y := hf.sdim_imageClosure_eq_of_injOn Y hi.injOn
  have hZ : (sum K).V.data.a Z = (K.length : ℤ) := by
    rw [hk,←hr,hu]
    exact ((sum K).V.pullback_ranks hf A.smooth Y).2.symm
  apply h A ha K hK hp Z (hf.imageClosure_defined hb ha he hY) (by omega) (by omega) (by omega) hZ
  apply closure_minimal (image_subset_iff.mpr (hd.trans ?_)) isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage hf.continuous)
  rintro t ⟨ht,ha',hr'⟩
  refine subset_closure ⟨subset_closure ⟨t,ht,rfl⟩,?_,?_⟩
  · apply (ha.singleton_iff_algebraicPoint _).mp
    apply (ha.definedOverAlgebraics_iff_invariant isClosed_singleton).mpr
    intro σ
    rw [image_singleton,←he,hb.act_of_algebraicPoint σ ha']
  rw [hy,hk]
  rw [hu] at hr'
  exact hr'

end
end ZilberPink.Coordinates.RankOneProducts
