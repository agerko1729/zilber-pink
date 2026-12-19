import ZilberPink.MultisectionGeometry
import ZilberPink.PeriodFactorCover

/-!
# From a dense finite-fiber parametrization to a multisection

Use the graph with the target as its first factor. The
common projection construction supplies a dense open
with a finite covering above it.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel Topology
noncomputable section

namespace CommonProjectionOpen

variable {A B : ModelObj} {Y : Subvariety (A.product B).X} (P : CommonProjectionOpen A B Y)

def baseEquiv : P.basePiece.B.M.Points ≃ₜ (A.M.restrictOpen P.isOpen).Points := by
  let C := P.basePiece.B.M
  let D := A.M.restrictOpen P.isOpen
  let e : C.Points ≃ D.Points :=
    { toFun := fun x => D.point ⟨(C.value x).val,(C.value x).property.1⟩
      invFun := fun x => C.point ⟨(D.value x).val,(D.value x).property,mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let h := A.M.sameCoordinates_restrictOpen P.isOpen
  exact ⟨e,h.isEmbedding_points.isInducing.continuous_iff.mpr P.baseEmbedding.continuous,
    P.baseEmbedding.isInducing.continuous_iff.mpr h.isEmbedding_points.continuous⟩

end CommonProjectionOpen

variable {A B C : ModelObj} {f : A.X → B.X} {g : C.X → A.X} (hf : A.M.RegularInCharts B.M f)

theorem ProjectiveModel.RegularInCharts.multisection_of_finite (hg : C.M.RegularInCharts A.M g)
    (hd : DenseRange (f ∘ g)) (hfin : ∀ t, ((f ∘ g) ⁻¹' {t}).Finite) :
    Nonempty (Multisection hf) := by
  let K := B.product C
  let e := (hf.comp hg).segreMk C.M.regular_id
  let Y : Subvariety K.X := e.imageClosure (whole C.X)
  have he : ∀ u ∈ (Y : Set K.X), u.fst = f (g u.snd) := by
    refine closure_minimal ?_ ((B.M.regular_fst C.M).isClosed_equalizer ((hf.comp hg).comp (B.M.regular_snd C.M)))
    rintro _ ⟨x,_,rfl⟩
    rfl
  have hp : (B.M.regular_fst C.M).imageClosure Y = whole B.X := by
    refine le_antisymm (subset_univ _) (fun b _ => closure_mono ?_ (hd b))
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨f (g x),x⟩,subset_closure ⟨x,mem_univ _,rfl⟩,rfl⟩
  have hm (b : B.X) : ((Y : Set K.X) ∩ Product.fst ⁻¹' {b}).Finite := by
    refine ((hfin b).image (fun t => (Product.mk b t : K.X))).subset ?_
    rintro ⟨u,v⟩ ⟨hu,rfl⟩
    exact ⟨v,(he _ hu).symm,rfl⟩
  obtain ⟨P⟩ := B.exists_commonProjectionOpen C Y hp hm
  let L := P.sourcePiece.B
  let t := g ∘ P.right
  have h (x : L.X) : f (t x) = P.left x := (he _ x.property.2).symm
  have ht (x : L.X) : f (t x) ∈ P.U := (h x).symm ▸ (P.toBase x).property.1
  let q := hf.cutMap (hg.comp P.regular_right) P.isOpen ht
  have heq : ⇑q.onPoints = P.baseEquiv ∘ P.regular_toBase.onPoints := by
    funext x
    exact congrArg (B.M.restrictOpen P.isOpen).point (Subtype.ext (h (L.M.value x)))
  have hc : IsCoveringMap q.onPoints := by rw [heq]; exact P.covering.homeomorph_comp P.baseEquiv
  let y := Classical.arbitrary L.X
  refine ⟨⟨L,t,hg.comp P.regular_right,P.U,P.isOpen,ht,hc,y,?_⟩⟩
  refine (P.finite_toBase hm (P.toBase y)).subset (fun x hx => ?_)
  exact Subtype.ext ((h x).symm.trans ((congrArg Subtype.val hx).trans (h y)))

end
end ZilberPink.Coordinates
