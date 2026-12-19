import ZilberPink.HorizontalCoverSpread

/-!
# Equivariant extension of a map to a stable target

The marked fiber of a pointed spread is arithmetically
dense in the total space. Equivariant equalities on the
fiber therefore hold throughout the spread.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} {z : A.X}

namespace PointedSpread

variable (D : PointedSpread A z)

theorem envelope_fiber : D.stableS.envelope (D.regular_i.imageClosure (whole A.X)) = whole D.S.X := by
  let Y := D.regular_i.imageClosure (whole A.X)
  have hy : sdim Y = sdim (whole A.X) := D.regular_i.sdim_imageClosure_eq_of_injOn (whole A.X) D.embedding.injective.injOn
  have he : D.regular.imageClosure Y = ZilberPink.point D.b := by
    have h : (Y : Set D.S.X) ⊆ D.p ⁻¹' {D.b} :=
      closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact D.p_i x) (isClosed_singleton.preimage D.regular.continuous)
    exact le_antisymm (closure_minimal (image_subset_iff.mpr h) isClosed_singleton)
      (singleton_subset_iff.mpr (subset_closure ⟨D.i z,subset_closure ⟨z,mem_univ _,rfl⟩,D.p_i z⟩))
  have hg : D.stableT.envelope (ZilberPink.point D.b) = whole D.T.X := SetLike.coe_injective D.generic
  have ht := D.regular.dimension_gain_envelope D.stableS D.stableT D.equivariant Y
  rw [he,hg,D.T.point_dim,hy] at ht
  by_contra hn
  have hl := sdim_strictMono D.S.smooth.1 (lt_of_le_of_ne (le_whole (D.stableS.envelope Y)) hn)
  rw [D.dimension] at hl
  omega

theorem eq_of_fiber {g h : D.S.X → B.X} (hg : D.S.M.RegularInCharts B.M g) (hh : D.S.M.RegularInCharts B.M h)
    (hb : B.M.StableOverAlgebraics) (he : ∀ σ t, g (D.stableS.act σ t) = hb.act σ (g t))
    (he' : ∀ σ t, h (D.stableS.act σ t) = hb.act σ (h t)) (hk : ∀ x, g (D.i x) = h (D.i x)) : g = h := by
  have hc := hg.isClosed_equalizer hh
  have hd := D.stableS.defined_of_mapsTo hc (fun σ t ht => (he σ t).trans ((congrArg (hb.act σ) ht).trans (he' σ t).symm))
  have hu : (D.stableS.envelope (D.regular_i.imageClosure (whole A.X)) : Set D.S.X) ⊆ {t | g t = h t} :=
    D.S.M.arithmeticClosure_minimal hd (closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact hk x) hc)
  rw [D.envelope_fiber] at hu
  exact funext fun t => hu (mem_univ t)

end PointedSpread

namespace ModelObj

variable (A B) (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics)

include hf hb in
theorem exists_equivariant_spread_map (z : A.X) :
    ∃ (D : PointedSpread A z) (g : D.S.X → B.X), D.fiberLoops.range = D.baseLoops.ker ∧
      D.S.M.RegularInCharts B.M g ∧ g ∘ D.i = f ∧ ∀ σ t, g (D.stableS.act σ t) = hb.act σ (g t) := by
  let C := A.ambient.product B
  let K := A.graphObj B hf
  let e := A.ambientGraph B f
  have he : C.intoAmbient ∘ e = K.intoAmbient := rfl
  obtain ⟨L,hL⟩ := Spread.exists_data_over (A := K) (z := z) C.intoAmbient_coordinates
    (A.ambientGraph_stable B hb) he
  have hy (y : L.S.obj.X) : L.pointed.ambient y ∈ range C.intoAmbient :=
    hL y.val ⟨y.property.1.1.1,L.Y_subset y.property.2⟩
  choose k hk₀ using hy
  have hu : C.intoAmbient ∘ k = L.pointed.ambient := funext hk₀
  have hk := C.intoAmbient_coordinates.regular_of_comp (hu.symm ▸ L.pointed.regular_ambient)
  have hk' : k ∘ L.incl = e := funext fun x =>
    C.isEmbedding_intoAmbient.injective ((hk₀ (L.incl x)).trans (congrFun he x).symm)
  have hC : C.M.StableOverAlgebraics := A.ambientGraph_stable B hb
  have hact (σ : ArithmeticAut) (y : L.S.obj.X) : k (L.S.stable.act σ y) = hC.act σ (k y) := by
    apply C.isEmbedding_intoAmbient.injective
    rw [C.intoAmbient_coordinates.act_eq hC C.ambient_stable,hk₀,hk₀]
    change (L.S.val (L.S.stable.act σ y)).snd = K.ambient_stable.act σ (L.S.val y).snd
    rw [L.S.act_val]
    exact congrArg Product.snd (L.P.D.M.act_segre K.ambient.M L.P.stable K.ambient_stable σ (L.S.val y))
  let R := L.pointed
  let D : PointedSpread A z :=
    { R with
      regular_i := R.regular_i.comp (A.regular_to_graph B hf)
      ambient := Product.fst ∘ k
      regular_ambient := (A.ambient.M.regular_fst B.M).comp hk
      recover := fun x => congrArg Product.fst (congrFun hk' x) }
  refine ⟨D,Product.snd ∘ k,?_,(A.ambient.M.regular_snd B.M).comp hk,funext fun x =>
    congrArg Product.snd (congrFun hk' x),fun σ y => (congrArg Product.snd (hact σ y)).trans
      (congrArg Product.snd (A.ambient.M.act_segre B.M A.ambient_stable hb σ (k y)))⟩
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

end ModelObj
end
end ZilberPink.Coordinates
