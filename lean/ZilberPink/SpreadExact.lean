import ZilberPink.SpreadCover
import ZilberPink.SpreadLoops
import ZilberPink.RelativePuncturesExact

/-!
# Exactness for the arithmetic spread of a pointed smooth variety

Lift vertical loop representatives from a complement of a
hypersurface through the finite covering in split projection
coordinates. Dense open surjectivity and the section carry
the result back to the whole spread.
-/

namespace ZilberPink.Coordinates

open Set Topology Filter PathCover ProjectiveModel
open scoped Topology

noncomputable section

namespace Spread.Data

variable {A : ModelObj} {z : A.X} {D : Data A z}

namespace Chart

variable (F : D.Chart) (p : PrimeChart.Pol (D.baseDim + D.fiberDim)) (h : PrimeChart.Pol D.baseDim)

def overMap : C(F.domain p h,D.pointed.overRegion (F.baseOpen h)) where
  toFun x := ⟨F.same.regular.onPoints x.val,((F.grid_mem p h (F.L.obj.M.value x.val)).mp x.property).2⟩
  continuous_toFun := (F.same.regular.onPoints.continuous.comp continuous_subtype_val).subtype_mk _

theorem range_overMap : range (F.overMap p h) =
    Subtype.val ⁻¹' (D.S.obj.M.value ⁻¹' F.totalOpen p) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ((F.grid_mem p h (F.L.obj.M.value t.val)).mp t.property).1
  intro hx
  let y := D.S.obj.M.value x.val
  let w : F.L.obj.X := ⟨D.S.val y,hx.1,y.property.2⟩
  have he : F.incl w = y := rfl
  have ht : F.L.obj.M.point w ∈ F.domain p h := (F.grid_mem p h w).mpr (by rw [he]; exact ⟨hx,x.property⟩)
  exact ⟨⟨_,ht⟩,Subtype.ext (congrArg D.S.obj.M.point he)⟩

theorem overMap_surjective (x : F.domain p h) :
    Function.Surjective (FundamentalGroup.map (F.overMap p h) x) := by
  have he : IsEmbedding (F.overMap p h) :=
    IsEmbedding.of_comp (F.overMap p h).continuous continuous_subtype_val
      (F.same.isEmbedding_points.comp IsEmbedding.subtypeVal)
  have hn : (F.totalOpen p).Nonempty :=
    ⟨F.incl (F.L.obj.M.value x.val),((F.grid_mem p h (F.L.obj.M.value x.val)).mp x.property).1⟩
  have ho : IsOpen (D.pointed.overRegion (F.baseOpen h)) :=
    ((F.isOpen_baseOpen h).preimage D.p_regular.continuous).preimage D.S.obj.M.continuous_value
  exact surjective_open_embedding (TraceBound.base_hasBasis D.S.obj.smooth)
    (D.S.obj.M.dense_in_points (F.isOpen_totalOpen p) hn)
    (D.S.obj.M.local_paths_in_points (F.isOpen_totalOpen p) hn D.S.obj.smooth)
    ho he (F.range_overMap p h) x

def parameterMap : C(D.pointed.baseRegion (F.baseOpen h),{t : Vec D.baseDim | MvPolynomial.eval t h ≠ 0}) where
  toFun y := ⟨D.T.obj.M.project F.i F.u (D.T.obj.M.value y.val),y.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (D.T.obj.M.project_continuousAt F.i F.u y.property.1).comp_of_eq
      continuous_subtype_val.continuousAt rfl

theorem parameterMap_isolated (y : D.pointed.baseRegion (F.baseOpen h)) (hy : D.T.obj.M.value y.val = D.b) :
    ∀ᶠ t in 𝓝 y, F.parameterMap h t = F.parameterMap h y → t = y := by
  have hs : D.T.obj.M.HasSectionAt (D.T.obj.M.value y.val) F.i F.u := by rw [hy]; exact F.section_base
  have ht := D.T.obj.M.project_isolated F.i F.u hs
  exact ((continuous_subtype_val.tendsto y).eventually ht).mono
    fun t ht he => Subtype.ext (ht (congrArg Subtype.val he))

def totalMap : C(F.domain p h,F.grid p h) where
  toFun := (F.grid p h).restrictPreimage (F.L.obj.M.project F.k F.q ∘ F.L.obj.M.value)
  continuous_toFun := ((F.L.obj.M.project_localHomeomorph F.k F.q F.sectionAt).continuous.comp
    continuous_subtype_val).subtype_mk _

theorem loopExact (x : F.domain p h) (hx : D.p (F.incl (F.L.obj.M.value x.val)) = D.b)
    (hc : IsCoveringMap (F.totalMap p h))
    (he : LoopExact (relativeProj p {t | MvPolynomial.eval t h ≠ 0})) :
    LoopExactAt D.pointed.regular.onPoints (D.S.obj.M.point (D.incl z)) := by
  let f := D.pointed.projection (F.baseOpen h)
  let i := F.overMap p h
  let j := F.parameterMap h
  have ht : LoopExactAt (j.comp (f.comp i)) x := by
    have hmap : (relativeProj p {t | MvPolynomial.eval t h ≠ 0}).comp (F.totalMap p h) =
        j.comp (f.comp i) := ContinuousMap.ext fun y => Subtype.ext (F.split (F.L.obj.M.value y.val)).2
    rw [← hmap]
    exact (he _).comp_cover hc
  have hv := ht.of_isolated j (F.parameterMap_isolated h (f (i x)) hx)
  have hl : LoopExactAt f (i x) := hv.of_surjective (F.overMap_surjective p h x)
  exact D.pointed.loopExact_of_open _ (F.isOpen_baseOpen h) (i x) hx hl

end Chart

variable (D)

theorem loopExact : LoopExactAt D.pointed.regular.onPoints (D.S.obj.M.point (D.incl z)) := by
  obtain ⟨F⟩ := D.exists_chart
  obtain ⟨p,hp,ha,hcover⟩ := F.L.obj.exists_coordinate_cover F.k F.q F.L.stable F.sectionAt
  obtain ⟨h,hh,hb,he⟩ := exists_relative_exact p hp ha
  obtain ⟨x,hx⟩ := F.exists_point p h hp ha hh hb
  exact F.loopExact p h x hx (hcover _ (F.isOpen_grid p h) (fun _ ht => ht.2)).1
    (he _ (isOpen_ne_fun h.continuous_eval continuous_const) Subset.rfl)

theorem exact_loops : D.pointed.fiberLoops.range = D.pointed.baseLoops.ker :=
  D.pointed.exact_loops D.loopExact

end Spread.Data

theorem ModelObj.exists_exact_pointedSpread (A : ModelObj) (z : A.X) :
    ∃ D : PointedSpread A z, D.fiberLoops.range = D.baseLoops.ker ∧
      Function.RightInverse D.sectionLoops D.baseLoops := by
  obtain ⟨D⟩ := Spread.exists_data A z
  exact ⟨D.pointed,D.exact_loops,D.pointed.split_loops⟩

end
end ZilberPink.Coordinates
