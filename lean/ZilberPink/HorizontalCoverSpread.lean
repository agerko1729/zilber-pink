import ZilberPink.HorizontalCoverGraph

/-!
# Spreading a map that detects the fundamental group

The entire graph is smooth. Projection from the graph
recovers the original coordinates, and the map to
the stable target detects the fiber group.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X}

theorem PointedSpread.faithful_of_map {z : A.X} (D : PointedSpread A z) (hf : A.M.RegularInCharts B.M f)
    (hi : Injective (hf.loops z)) {g : D.S.X → B.X} (hg : D.S.M.RegularInCharts B.M g)
    (he : g ∘ D.i = f) : Injective D.fiberLoops := by
  have ht : hg.onPoints.comp D.regular_i.onPoints = hf.onPoints :=
    ContinuousMap.ext fun x => congrArg B.M.point (congrFun he (A.M.value x))
  have hj : Injective (FundamentalGroup.map (hg.onPoints.comp D.regular_i.onPoints) (A.M.point z)) := by
    rw [ht]
    exact hi
  rw [PathCover.loops_comp] at hj
  exact fun _ _ h => hj (congrArg (hg.loops (D.i z)) h)

namespace ModelObj

variable (A B) (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics)

include hf hb in
theorem exists_exact_spread_map (z : A.X) :
    ∃ (D : PointedSpread A z) (g : D.S.X → B.X), D.fiberLoops.range = D.baseLoops.ker ∧
      D.S.M.RegularInCharts B.M g ∧ g ∘ D.i = f := by
  let C := A.ambient.product B
  let K := A.graphObj B hf
  let e := A.ambientGraph B f
  have he : C.intoAmbient ∘ e = K.intoAmbient := rfl
  obtain ⟨L,hL⟩ := Spread.exists_data_over (A := K) (z := z) C.intoAmbient_coordinates
    (A.ambientGraph_stable B hb) he
  obtain ⟨k,hk,hk'⟩ := L.exists_map C.intoAmbient_coordinates he hL
  let R := L.pointed
  let D : PointedSpread A z :=
    { R with
      regular_i := R.regular_i.comp (A.regular_to_graph B hf)
      ambient := Product.fst ∘ k
      regular_ambient := (A.ambient.M.regular_fst B.M).comp hk
      recover := fun x => congrArg Product.fst (congrFun hk' x) }
  refine ⟨D,Product.snd ∘ k,?_,(A.ambient.M.regular_snd B.M).comp hk,funext fun x =>
    congrArg Product.snd (congrFun hk' x)⟩
  change D.fiberLoops.range = R.baseLoops.ker
  rw [← L.exact_loops]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    refine ⟨(A.regular_to_graph B hf).loops z a,?_⟩
    exact (DFunLike.congr_fun (PathCover.loops_comp R.regular_i.onPoints (A.regular_to_graph B hf).onPoints
      (A.M.point z)) a).symm
  rintro _ ⟨a,rfl⟩
  refine ⟨(A.regular_from_graph B hf).loops z a,?_⟩
  exact (DFunLike.congr_fun (PathCover.loops_comp D.regular_i.onPoints (A.regular_from_graph B hf).onPoints
    (K.M.point z)) a).symm

include hb in
theorem spreadsMap_of_injective (hi : ∀ z, Injective (hf.loops z)) : A.SpreadsMap B.M f := by
  intro z
  obtain ⟨D,g,hd,hg,he⟩ := A.exists_exact_spread_map B hf hb z
  exact ⟨⟨D,hd,D.faithful_of_map hf (hi z) hg he⟩,g,hg,he⟩

include hb in
theorem spreadsMap_of_cover (hc : IsCoveringMap hf.onPoints) : A.SpreadsMap B.M f :=
  A.spreadsMap_of_injective B hf hb fun z => PathCover.loops_injective_cover hc (A.M.point z)

end ModelObj
end
end ZilberPink.Coordinates
