import ZilberPink.AffineBoundaryTest
import ZilberPink.ChartCover

/-!
# A finite covering from prescribed arithmetic coordinates

When the selected coordinates give a local inverse at every
point, exclude the projection of the graph boundary. Above
any open subset avoiding the resulting polynomial the map
is a covering with finite fibers.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Topology Function ProjectiveModel

private theorem restrict_localHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) {U : Set Y} (hu : IsOpen U) :
    IsLocalHomeomorph (U.restrictPreimage f) := by
  have ha : IsOpenEmbedding (Subtype.val : U → Y) :=
    ⟨IsEmbedding.subtypeVal,by rwa [Subtype.range_val]⟩
  have hb : IsOpenEmbedding (Subtype.val : (f ⁻¹' U) → X) :=
    ⟨IsEmbedding.subtypeVal,by rw [Subtype.range_val]; exact hu.preimage hf.continuous⟩
  have hc : IsLocalHomeomorph (Subtype.val ∘ U.restrictPreimage f) := hf.comp hb.isLocalHomeomorph
  exact hc.of_comp ha.isLocalHomeomorph ((hf.continuous.comp continuous_subtype_val).subtype_mk _)

variable (B : ModelObj) {d : ℕ} (j : Fin B.n) (q : Fin d → Fin B.n)

theorem regular_project (hj : ∀ x, B.M.rep x j ≠ 0) :
    B.M.RegularInCharts (Ambient.target d).M (Ambient.embed ∘ B.M.project j q) := by
  let P : Fin (d+1) → PrimeChart.Pol B.n := Fin.cons 1 (fun i => MvPolynomial.X (q i))
  intro x
  refine ⟨univ,j,(0 : Fin (d+1)),P,fun _ => 1,isOpen_univ,mem_univ x,fun y _ => ?_⟩
  obtain ⟨h,he⟩ := Ambient.chart_embed (B.M.project j q y)
  refine ⟨hj y,h,fun k => ⟨by simp,?_⟩⟩
  change (Ambient.model (d+1)).chart 0 (Ambient.embed (B.M.project j q y)) k = _
  rw [he,map_one,div_one]
  refine Fin.cases ?_ (fun i => ?_) k
  · exact (map_one _).symm
  exact (MvPolynomial.eval_X (f := B.M.chart j y) (q i)).symm

theorem exists_coordinate_cover (hs : B.M.StableOverAlgebraics)
    (h : ∀ x, B.M.HasSectionAt x j q) :
    ∃ p : PrimeChart.Pol d, p ≠ 0 ∧ PrimeChart.ArithmeticProjection.Algebraic p ∧
      ∀ U : Set (Vec d), IsOpen U → U ⊆ {v | MvPolynomial.eval v p ≠ 0} →
        let f := U.restrictPreimage (B.M.project j q ∘ B.M.value)
        IsCoveringMap f ∧ ∀ y, (f ⁻¹' {y}).Finite := by
  let A := Ambient.target d
  let K := B.ambient.product A
  let f : B.X → A.X := Ambient.embed ∘ B.M.project j q
  let g := B.ambientGraph A f
  have hf : B.M.RegularInCharts A.M f := B.regular_project j q (fun x => (h x).1)
  have he (σ : ArithmeticAut) (x : B.X) : f (hs.act σ x) = (Ambient.stable (d+1)).act σ (f x) := by
    change Ambient.embed _ = _
    rw [show B.M.project j q (hs.act σ x) = σ ∘ B.M.project j q x from by
      unfold project
      rw [(hs.chart_act σ (h x).1).2,comp_assoc]]
    exact Ambient.embed_equivariant σ _
  have hd : B.M.SmoothOfDim d := fun x => ⟨j,(h x).1,q,(h x).2⟩
  obtain ⟨p,hp,ha,ht⟩ := B.affine_boundary_test hs hf he (le_of_eq (congrArg Int.ofNat hd.eq_height.symm))
  refine ⟨p,hp,ha,fun U hu hU => ?_⟩
  haveI := K.M.compactSpace_points_iff.mpr
    (B.ambient.M.projective_segre A.M B.ambient_projective (Ambient.projective (d+1))).classicallyCompact
  let v := B.M.project j q ∘ B.M.value
  let π := (B.ambient.M.regular_snd A.M).onPoints
  let ι := (B.regular_ambientGraph A hf).onPoints
  let z := fun y : U => A.M.point (Ambient.embed y.val)
  let S := K.M.value ⁻¹' closure (range g)
  have hz : Continuous z := Ambient.continuous_embed.comp continuous_subtype_val
  have hj : Injective z := fun _ _ he => Subtype.ext (Ambient.embed_injective (congrArg A.M.value he))
  have hi : IsEmbedding ι := by
    apply IsEmbedding.of_comp ι.continuous (B.ambient.M.regular_fst A.M).onPoints.continuous
    exact B.intoAmbient_coordinates.isEmbedding_points
  let i := fun t : v ⁻¹' U => ι t.val
  have he' (t : v ⁻¹' U) : π (i t) = z (U.restrictPreimage v t) := rfl
  have hr : range i = S ∩ π ⁻¹' range z := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      have hg : K.M.value (i x) ∈ closure (range g) := subset_closure ⟨B.M.value x.val,rfl⟩
      exact ⟨hg,_,(he' x).symm⟩
    rintro ⟨ht',y,hy⟩
    have hh : Ambient.embed y.val = (K.M.value t).snd := congrArg A.M.value hy
    obtain ⟨x,hx⟩ := ht (K.M.value t) ht' y.val hh (hU y.property)
    have hxy : v (B.M.point x) = y.val := Ambient.embed_injective ((congrArg Product.snd hx).trans hh.symm)
    exact ⟨⟨B.M.point x,show v (B.M.point x) ∈ U from hxy.symm ▸ y.property⟩,congrArg K.M.point hx⟩
  exact covering_of_closed_graph (restrict_localHomeomorph (B.M.project_localHomeomorph j q h) hu)
    (hi.comp IsEmbedding.subtypeVal) hz hj π.continuous he' (isClosed_closure.preimage K.M.continuous_value) hr

end ZilberPink.Coordinates.ModelObj
