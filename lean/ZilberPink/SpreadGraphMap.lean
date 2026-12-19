import ZilberPink.SpreadMapCoordinates
import ZilberPink.PGAmbientGraph
import ZilberPink.SpreadRetraction

/-!
# Extending a regular map to a stable target on a faithful spread

Use the ambient graph of the map as coordinates on a
dense open. The marked open of the source is independent
of the variation on the target and of the base point.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Function Topology ProjectiveModel
noncomputable section

variable (A B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics)

include hf hb in
theorem exists_spread_map : ∃ P : SmoothPiece A (whole A.X), P.B.SpreadsMap B.M (f ∘ P.val) := by
  let C := A.ambient.product B
  let hC := A.ambientGraph_stable B hb
  let e := A.ambientGraph B f
  have hreg : A.M.RegularInCharts C.M e := A.regular_ambientGraph B hf
  have he : IsEmbedding e := A.isEmbedding_ambientGraph B hf
  obtain ⟨U,D,hu,hd,heq⟩ := A.isLocallyClosed_range_ambientGraph B hf
  let Y := hreg.imageClosure (whole A.X)
  have hY : (Y : Set C.X) = closure (range e) := by
    change closure (e '' univ) = _
    rw [image_univ]
  have hy : range e ⊆ (Y : Set C.X) := hY.symm ▸ subset_closure
  have hur : range e ⊆ U := heq.subset.trans inter_subset_left
  have hy' : U ∩ (Y : Set C.X) ⊆ range e := by
    rw [hY,heq]
    exact inter_subset_inter_right _ (closure_minimal inter_subset_right hd)
  let T := U ∩ C.M.goodCoordinates Y (Order.height Y).toNat
  have ho : IsOpen T := hu.inter (C.M.isOpen_goodCoordinates _ _)
  have hn : (T ∩ (Y : Set C.X)).Nonempty := by
    obtain ⟨w,hw,hw'⟩ := C.M.exists_goodCoordinates Y
    let t := e (Classical.arbitrary A.X)
    obtain ⟨v,hv,hv'⟩ := Y.isIrreducible.2 _ _ hu (C.M.isOpen_goodCoordinates _ _)
      ⟨t,hy (mem_range_self _),hur (mem_range_self _)⟩ ⟨w,hw',hw⟩
    exact ⟨v,hv',hv⟩
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho hn)
  let K : ModelObj := ⟨_,C.n,C.M.onOpenClosed ho Y.isClosed,
    (C.M.smooth_on_goodCoordinates ho (fun _ h => h.1.2)).smooth⟩
  let i : K.X → C.X := Subtype.val
  have hi : K.M.RegularInCharts C.M i := (C.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular
  have ha (x : K.X) : i x ∈ range e := hy' ⟨x.property.1.1,x.property.2⟩
  choose j hj using ha
  have hcomp : e ∘ j = i := funext hj
  have hjr : K.M.RegularInCharts A.M j := by
    apply A.intoAmbient_coordinates.regular_of_comp
    have hc : A.intoAmbient ∘ j = Product.fst ∘ i := funext fun x => congrArg Product.fst (hj x)
    rw [hc]
    exact (A.ambient.M.regular_fst B.M).comp hi
  have hje : IsEmbedding j := by
    apply IsEmbedding.of_comp hjr.continuous hreg.continuous
    rw [hcomp]
    exact IsEmbedding.subtypeVal
  have hjt : range j = e ⁻¹' T ∩ (whole A.X : Set A.X) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨?_,mem_univ _⟩
      change e (j t) ∈ T
      rw [hj]
      exact t.property.1
    intro hx
    let t : K.X := ⟨e x,hx.1,hy (mem_range_self x)⟩
    exact ⟨t,he.injective (hj t)⟩
  let P : SmoothPiece A (whole A.X) := ⟨K,j,hjr,hje,e ⁻¹' T,ho.preimage hreg.continuous,hjt⟩
  obtain ⟨R,hR⟩ := Spread.exists_piece_over (A := K) (f := i) C.intoAmbient_coordinates hC rfl
  refine ⟨P.refineOpen R,fun z => ?_⟩
  obtain ⟨S,k,hk,hk'⟩ := hR z
  refine ⟨S,Product.snd ∘ k,(A.ambient.M.regular_snd B.M).comp hk,?_⟩
  funext x
  exact congrArg Product.snd ((congrFun hk' x).trans (hj (R.val x)).symm)

include hf hb in
theorem exists_spread_pullbacks : ∃ P : SmoothPiece A (whole A.X),
    ∀ z : P.B.X, ∃ D : FaithfulSpread P.B z, ∀ (r : ℕ) (V : Variation B.M r),
      ∃ W : Variation D.S.M r, W.pullback D.regular_i = (V.pullback hf).pullback P.regular ∧
        D.FiniteTraceOrbit ((V.pullback hf).pullback P.regular) := by
  obtain ⟨P,hP⟩ := A.exists_spread_map B hf hb
  refine ⟨P,fun z => ?_⟩
  obtain ⟨D,k,hk,he⟩ := hP z
  refine ⟨D,fun r V => ?_⟩
  have hv : (V.pullback hk).pullback D.regular_i = (V.pullback hf).pullback P.regular :=
    V.pullback_comp_eq hk D.regular_i (hf.comp P.regular) he
  exact ⟨V.pullback hk,hv,hv ▸ D.finite_of_pullback _⟩

end
end ZilberPink.Coordinates.ModelObj
