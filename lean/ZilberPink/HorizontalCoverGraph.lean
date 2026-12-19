import ZilberPink.SpreadGraphMap

/-!
# A smooth graph model on the original carrier

Projection to the source coordinates recovers a local
injective projection of the same dimension. The graph
can therefore be spread with its entire source intact.
-/

namespace ZilberPink.Coordinates

open Set Filter Function ProjectiveModel Topology
open scoped Topology
noncomputable section

namespace ProjectiveModel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def onEmbedding (M : ProjectiveModel Y n) {f : X → Y} (h : IsEmbedding f) (hl : IsLocallyClosed (range f)) :
    ProjectiveModel X n where
  rep := M.rep ∘ f
  nonzero x := M.nonzero (f x)
  injective x y c hc he := h.injective (M.injective _ _ c hc he)
  locallyClosed := by
    obtain ⟨U,T,hu,ht,he⟩ := hl
    obtain ⟨C,D,hc,hd,hv⟩ := (M.onOpenClosed hu ht).locallyClosed
    refine ⟨C,D,hc,hd,fun v hn => ?_⟩
    rw [hv v hn]
    constructor
    · rintro ⟨u,c,hc,h⟩
      obtain ⟨x,hx⟩ := he.symm.subset u.property
      exact ⟨x,c,hc,h.trans (congrArg (fun t => c • M.rep t) hx.symm)⟩
    rintro ⟨x,c,hc,he'⟩
    exact ⟨⟨f x,he.subset (mem_range_self _)⟩,c,hc,he'⟩
  closed_iff U := by
    constructor
    · intro hu
      obtain ⟨D,hd,rfl⟩ := h.isInducing.isClosed_iff.mp hu
      obtain ⟨C,hc,rfl⟩ := (M.closed_iff _).mp hd
      exact ⟨C,hc,rfl⟩
    rintro ⟨C,hc,rfl⟩
    exact ((M.closed_iff _).mpr ⟨C,hc,rfl⟩).preimage h.continuous

theorem smooth_of_goodCoordinates [IrreducibleSpace X] (M : ProjectiveModel X n)
    (h : ∀ x, x ∈ M.goodCoordinates univ (Order.height (whole X)).toNat) : M.Smooth := by
  refine ⟨M.height_lt_top _,fun x => ?_⟩
  obtain ⟨j,q,hq⟩ := h x
  let t : ↥(univ ∩ (whole X : Set X)) := ⟨x,mem_univ _,mem_univ _⟩
  obtain ⟨hj,s,hs,hr,i,hi,U,hU,he⟩ :=
    M.section_of_coordinateTest (Y := whole X) (q := q) (j := j) isOpen_univ t rfl hq
  refine ⟨j,hj,q,s,hs,?_,i,hi,U,hU,fun y => he ⟨y,mem_univ _,mem_univ _⟩⟩
  exact hr.mono fun _ ⟨h₁,y,h₂,h₃⟩ => ⟨h₁,y.val,h₂,h₃⟩

end ProjectiveModel

namespace ModelObj

variable (A B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

def graphModel : ProjectiveModel A.X (A.n*B.n) :=
  (A.ambient.product B).M.onEmbedding (A.isEmbedding_ambientGraph B hf) (A.isLocallyClosed_range_ambientGraph B hf)

theorem graph_same : (A.graphModel B hf).SameCoordinates (A.ambient.product B).M (A.ambientGraph B f) :=
  fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem graph_smooth : (A.graphModel B hf).Smooth := by
  let K := A.graphModel B hf
  apply K.smooth_of_goodCoordinates
  intro x
  obtain ⟨i,hi,q,s,_,_,hn⟩ := A.smooth.2 x
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero (f x))
  let l := Segre.index i j
  let p := fun t => Segre.index (q t) j
  have hh (y : A.X) : K.rep y l ≠ 0 ↔ A.M.rep y i ≠ 0 ∧ B.M.rep (f y) j ≠ 0 := by
    change (A.ambient.M.segre B.M).rep (A.ambientGraph B f y) (Segre.index i j) ≠ 0 ↔ _
    rw [A.ambient.M.segre_nonzero_iff]
    exact and_congr (A.intoAmbient_coordinates.chart_ne_iff y i) Iff.rfl
  let π : Vec (A.n*B.n) → Vec A.n := Segre.col j
  have hp (y : A.X) (hy : K.rep y l ≠ 0) : π (K.chart l y) = A.M.chart i y :=
    (A.ambient.M.segre_chart_col B.M (u := A.ambientGraph B f y) ((hh y).mp hy).2).trans
      (A.intoAmbient_coordinates.chart_eq i y)
  have hx := (hh x).mpr ⟨hi,hj⟩
  obtain ⟨U,hU,he⟩ := hn.in_chart hi
  have hπ : Continuous π := continuous_pi fun _ => continuous_apply _
  rw [← hp x hx] at hU
  refine ⟨l,p,hx,(K.notMem_collisionClosure_iff isOpen_univ.isLocallyClosed x hx).mpr
    ⟨π ⁻¹' U,hπ.continuousAt hU,?_⟩⟩
  rintro ⟨y,z⟩ ⟨_,_,hy,hz,heq,hne⟩ hyU hzU
  change π (K.chart l y) ∘ q = π (K.chart l z) ∘ q at heq
  change π (K.chart l y) ∈ U at hyU
  change π (K.chart l z) ∈ U at hzU
  rw [hp y hy] at heq hyU
  rw [hp z hz] at heq hzU
  have hy' := ((hh y).mp hy).1
  have hz' := ((hh z).mp hz).1
  exact hne (A.M.eq_of_chart_eq hy' hz'
    ((he _ hy' hyU).2.symm.trans ((congrArg s heq).trans (he _ hz' hzU).2)))

def graphObj : ModelObj := ⟨A.X,_,A.graphModel B hf,A.graph_smooth B hf⟩

theorem regular_to_graph : A.M.RegularInCharts (A.graphObj B hf).M id :=
  (A.graph_same B hf).regular_of_comp (A.regular_ambientGraph B hf)

theorem regular_from_graph : (A.graphObj B hf).M.RegularInCharts A.M id :=
  A.intoAmbient_coordinates.regular_of_comp ((A.ambient.M.regular_fst B.M).comp (A.graph_same B hf).regular)

end ModelObj
end
end ZilberPink.Coordinates
