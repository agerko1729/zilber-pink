import ZilberPink.SpreadTotal

/-!
# An arithmetic model containing the given pointed variety as a fiber

Both coordinate models are smooth and irreducible. The
projection and section are regular and commute with arithmetic
automorphisms. The marked parameter is generic over the
algebraic numbers. The fiber inclusion is a regular closed
embedding. No local system is assumed or constructed here.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel Topology

/-- In ordinary holomorphic coordinates the map forgets the last `e` variables. -/
def ModelObj.RelativeSmooth (S T : ModelObj) (p : S.X → T.X) (d e : ℕ) : Prop :=
  ∀ x, ∃ (j : Fin S.n) (k : Fin T.n) (u : Fin (d+e) → Fin S.n) (v : Fin d → Fin T.n),
    S.M.HasSectionAt x j u ∧ T.M.HasSectionAt (p x) k v ∧
    S.M.Near x (fun y => HodgeSum.left (S.M.chart j y ∘ u) = T.M.chart k (p y) ∘ v)

structure PointedSpread (A : ModelObj) (z : A.X) where
  T : ModelObj
  S : ModelObj
  stableT : T.M.StableOverAlgebraics
  stableS : S.M.StableOverAlgebraics
  b : T.X
  generic : T.M.arithmeticClosure {b} = univ
  p : S.X → T.X
  regular : S.M.RegularInCharts T.M p
  equivariant : ∀ σ t, p (stableS.act σ t) = stableT.act σ (p t)
  smooth : S.RelativeSmooth T p (Order.height (whole T.X)).toNat (Order.height (whole A.X)).toNat
  s : T.X → S.X
  regular_section : T.M.RegularInCharts S.M s
  equivariant_section : ∀ σ t, s (stableT.act σ t) = stableS.act σ (s t)
  section_eq : Function.RightInverse s p
  i : A.X → S.X
  regular_i : A.M.RegularInCharts S.M i
  embedding : IsClosedEmbedding i
  fiber : range i = p ⁻¹' {b}
  center : i z = s b
  ambient : S.X → A.ambient.X
  regular_ambient : S.M.RegularInCharts A.ambient.M ambient
  recover : ∀ x, ambient (i x) = A.intoAmbient x
  dimension : sdim (whole S.X) = sdim (whole T.X) + sdim (whole A.X)

theorem PointedSpread.regular_iff {A : ModelObj} {z : A.X} (D : PointedSpread A z)
    {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (f : X → A.X) :
    M.RegularInCharts A.M f ↔ M.RegularInCharts D.S.M (D.i ∘ f) := by
  refine ⟨D.regular_i.comp,fun h => ?_⟩
  have hh := D.regular_ambient.comp h
  have he : D.ambient ∘ D.i ∘ f = A.intoAmbient ∘ f := funext fun x => D.recover (f x)
  rw [he] at hh
  intro x
  obtain ⟨U,j,k,F,G,hU,hx,hy⟩ := hh x
  refine ⟨U,j,k,F,G,hU,hx,fun t ht => ?_⟩
  obtain ⟨hj,hk,hv⟩ := hy t ht
  refine ⟨hj,(A.intoAmbient_coordinates.chart_ne_iff (f t) k).mp hk,?_⟩
  rw [← A.intoAmbient_coordinates.chart_eq k (f t)]
  exact hv

noncomputable section

namespace Spread.Data

variable {A : ModelObj} {z : A.X} (D : Data A z)

def totalOpen : Set D.B.X := D.U ∩ D.splitOpen

theorem open_totalOpen : IsOpen D.totalOpen := D.openU.inter D.open_splitOpen

theorem invariant_totalOpen (σ : ArithmeticAut) : MapsTo (D.stable.act σ) D.totalOpen D.totalOpen :=
  fun _ h => ⟨D.stableU σ h.1,D.invariant_splitOpen σ h.2⟩

theorem mem_totalOpen (x : A.X) : D.i x ∈ D.totalOpen := ⟨D.mem_U x,D.mem_split x⟩

def baseOpen : Set D.P.D.X :=
  D.P.D.M.goodCoordinates D.C (Order.height D.C).toNat ∩ D.sectionMap ⁻¹' D.totalOpen

theorem open_baseOpen : IsOpen D.baseOpen :=
  (D.P.D.M.isOpen_goodCoordinates _ _).inter (D.open_totalOpen.preimage D.section_regular.continuous)

theorem invariant_baseOpen (σ : ArithmeticAut) : MapsTo (D.P.stable.act σ) D.baseOpen D.baseOpen := by
  intro t ht
  refine ⟨D.P.stable.mapsTo_goodCoordinates (D.P.stable.mapsTo_envelope _) _ σ ht.1,?_⟩
  change D.sectionMap (D.P.stable.act σ t) ∈ D.totalOpen
  rw [D.section_equivariant]
  exact D.invariant_totalOpen σ ht.2

theorem mem_baseOpen : D.P.b ∈ D.baseOpen := ⟨D.good_base,show D.sectionMap D.P.b ∈ D.totalOpen from
  D.section_center.symm ▸ D.mem_totalOpen z⟩

def T : OpenModel D.P.D D.P.stable D.C where
  U := D.baseOpen
  isOpen := D.open_baseOpen
  nonempty := ⟨D.P.b,D.mem_baseOpen,D.mem_C⟩
  invariant σ _ h := ⟨D.invariant_baseOpen σ h.1,D.P.stable.mapsTo_envelope _ σ h.2⟩
  good _ h := h.1.1

def S : OpenModel D.B D.stable D.Y where
  U := D.totalOpen ∩ D.proj ⁻¹' D.baseOpen
  isOpen := D.open_totalOpen.inter (D.open_baseOpen.preimage D.proj_regular.continuous)
  nonempty := ⟨D.i z,⟨D.mem_totalOpen z,D.mem_baseOpen⟩,D.mem_Y z⟩
  invariant σ x h := by
    refine ⟨⟨D.invariant_totalOpen σ h.1.1,?_⟩,D.stable.mapsTo_envelope _ σ h.2⟩
    change D.proj (D.stable.act σ x) ∈ D.baseOpen
    rw [D.proj_equivariant]
    exact D.invariant_baseOpen σ h.1.2
  good _ h := D.splitOpen_good h.1.1.2

def b : D.T.obj.X := ⟨D.P.b,D.mem_baseOpen,D.mem_C⟩

def p (t : D.S.obj.X) : D.T.obj.X := ⟨D.proj t.val,t.property.1.2,D.mapsTo t.property.2⟩

def s (t : D.T.obj.X) : D.S.obj.X :=
  ⟨D.sectionMap t.val,⟨t.property.1.2,t.property.1⟩,D.section_mapsTo t.property.2⟩

def incl (x : A.X) : D.S.obj.X := ⟨D.i x,⟨D.mem_totalOpen x,D.mem_baseOpen⟩,D.mem_Y x⟩

theorem p_regular : D.S.obj.M.RegularInCharts D.T.obj.M D.p :=
  D.T.regular_of_val (D.proj_regular.comp D.S.regular)

theorem incl_regular : A.M.RegularInCharts D.S.obj.M D.incl := D.S.regular_of_val D.i_regular

theorem range_incl : range D.incl = D.p ⁻¹' {D.b} := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  intro ht
  have he : t.val.fst = D.P.b := congrArg D.T.val ht
  have hh : t.val ∈ D.U ∩ D.H := ⟨t.property.1.1.1,D.Y_subset t.property.2⟩
  have he' : Product.mk D.P.b t.val.snd = t.val := Product.ext he.symm rfl
  obtain ⟨x,hx⟩ := (D.fiber t.val.snd).mp (he'.symm ▸ hh)
  exact ⟨x,D.S.val_injective (Product.ext he.symm hx)⟩

theorem isClosedEmbedding : IsClosedEmbedding D.incl := by
  have ht : Continuous (fun x : D.S.obj.X => x.val.snd) :=
    (D.P.D.M.regular_snd A.ambient.M).continuous.comp D.S.regular.continuous
  refine ⟨IsEmbedding.of_comp D.incl_regular.continuous ht A.isEmbedding_intoAmbient,?_⟩
  rw [D.range_incl]
  exact isClosed_singleton.preimage D.p_regular.continuous

theorem p_smooth : D.S.obj.RelativeSmooth D.T.obj D.p
    (Order.height (whole D.T.obj.X)).toNat (Order.height (whole A.X)).toNat := by
  have he : (Order.height (whole D.T.obj.X)).toNat = (Order.height D.C).toNat := by
    have := D.T.dimension
    unfold sdim at this
    omega
  rw [he]
  intro x
  obtain ⟨i,j,u,v,h₁,h₂⟩ := x.property.1.1.2
  let J := Fin.append (fun k => Segre.index (u k) j) (fun k => Segre.index i (v k))
  refine ⟨Segre.index i j,i,J,u,?_,?_,?_⟩
  · exact D.B.M.section_of_coordinateTest D.S.isOpen x D.dimension h₂
  · exact D.P.D.M.section_of_coordinateTest D.T.isOpen (D.p x) rfl h₁
  refine ⟨Segre.index i j,h₂.1,univ,Filter.univ_mem,fun y hy _ => funext fun k => ?_⟩
  have hj := ((D.P.D.M.segre_nonzero_iff A.ambient.M).mp hy).2
  simp only [HodgeSum.left,Function.comp_apply,J,Fin.append_left]
  exact congrFun (D.P.D.M.segre_chart_col A.ambient.M hj) (u k)

def pointed : PointedSpread A z where
  T := D.T.obj
  S := D.S.obj
  stableT := D.T.stable
  stableS := D.S.stable
  b := D.b
  generic := D.T.generic D.b rfl
  p := D.p
  regular := D.p_regular
  equivariant σ t := by
    apply D.T.val_injective
    rw [D.T.act_val]
    change D.proj (D.S.val (D.S.stable.act σ t)) = _
    rw [D.S.act_val,D.proj_equivariant]
    rfl
  smooth := D.p_smooth
  s := D.s
  regular_section := D.S.regular_of_val (D.section_regular.comp D.T.regular)
  equivariant_section σ t := by
    apply D.S.val_injective
    rw [D.S.act_val]
    change D.sectionMap (D.T.val (D.T.stable.act σ t)) = _
    rw [D.T.act_val,D.section_equivariant]
    rfl
  section_eq _ := rfl
  i := D.incl
  regular_i := D.incl_regular
  embedding := D.isClosedEmbedding
  fiber := D.range_incl
  center := D.S.val_injective D.section_center.symm
  ambient y := y.val.snd
  regular_ambient := (D.P.D.M.regular_snd A.ambient.M).comp D.S.regular
  recover _ := rfl
  dimension := by rw [D.S.dimension,D.T.dimension]; unfold sdim; rw [D.dimension,Nat.cast_add]

end Spread.Data

theorem ModelObj.exists_pointedSpread (A : ModelObj) (z : A.X) : Nonempty (PointedSpread A z) := by
  obtain ⟨D⟩ := Spread.exists_data A z
  exact ⟨D.pointed⟩

end
end ZilberPink.Coordinates
