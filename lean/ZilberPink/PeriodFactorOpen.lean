import ZilberPink.PeriodFactorCoordinates
import ZilberPink.PeriodFactorBoundary
import ZilberPink.PeriodRationalImageOpen

/-!
# One dense open works for every sheet

Remove the image of the exceptional set in the source,
the boundary of the graph, and points outside the image.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel Segre

private theorem meet_open {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (h : U.Nonempty) (k : V.Nonempty) :
    (U ∩ V).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  obtain ⟨t,_,ht⟩ := (whole X).isIrreducible.2 U V hu hv ⟨x,mem_univ _,hx⟩ ⟨y,mem_univ _,hy⟩
  exact ⟨t,ht⟩

variable (A B : ModelObj) (Y : Subvariety (A.product B).X)

structure CommonProjectionOpen where
  i : Fin A.n
  j : Fin B.n
  q : Fin (Order.height (whole A.X)).toNat → Fin A.n
  U : Set A.X
  isOpen : IsOpen U
  nonempty : U.Nonempty
  in_image : U ⊆ Product.fst '' (Y : Set (A.product B).X)
  base : U ⊆ A.M.coordinateTest (whole A.X) i q
  source : Product.fst ⁻¹' U ∩ (Y : Set (A.product B).X) ⊆
    (A.product B).M.coordinateTest Y (index i j) (fun k => index (q k) j)
  dimension : (Order.height Y).toNat = (Order.height (whole A.X)).toNat
  boundary : ∀ u ∈ closure ((A.product B).ambientGraph A Product.fst '' (Y : Set (A.product B).X)),
    u.snd ∈ U → u ∈ (A.product B).ambientGraph A Product.fst '' (Y : Set (A.product B).X)

theorem ModelObj.exists_commonProjectionOpen (hp : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (h : ∀ x, ((Y : Set (A.product B).X) ∩ Product.fst ⁻¹' {x}).Finite) :
    Nonempty (CommonProjectionOpen A B Y) := by
  let K := A.product B
  let f : K.X → A.X := Product.fst
  have hf : K.M.RegularInCharts A.M f := A.M.regular_fst B.M
  have hd : sdim Y = sdim (whole A.X) := ((hf.dimension_of_finite_fiberIn Y h).symm.trans (congrArg sdim hp))
  obtain ⟨i,j,q,x,hx,hb,hs⟩ := A.M.exists_common_coordinates B.M Y hp h
  let T := A.M.coordinateTest (whole A.X) i q
  let S := (A.product B).M.coordinateTest Y (index i j) (fun k => index (q k) j)
  let Z := (Y : Set K.X) \ S
  have ho := A.M.isOpen_coordinateTest (whole A.X) i q
  have hc : IsClosed Z := Y.isClosed.inter ((A.product B).M.isOpen_coordinateTest _ _ _).isClosed_compl
  have hZ : Z ⊂ (Y : Set K.X) := lt_of_le_of_ne diff_subset fun he => (he.ge hx).2 hs
  let W := (closure (f '' Z))ᶜ
  have hw : IsOpen W := isClosed_closure.isOpen_compl
  have hn : W.Nonempty := nonempty_compl.mpr (hf.closure_ne_univ hc hZ hd.le)
  obtain ⟨U,hu,hu',hi⟩ := hf.exists_open_in_image Y
  change hf.imageClosure Y = _ at hp
  rw [hp] at hu' hi
  obtain ⟨V,hv,hv',he⟩ := K.exists_graph_boundary_open A hf Y hd.le
  have hdim : (Order.height Y).toNat = (Order.height (whole A.X)).toNat := by unfold sdim at hd; omega
  refine ⟨⟨i,j,q,(T ∩ W) ∩ (U ∩ V),(ho.inter hw).inter (hu.inter hv),
    meet_open (ho.inter hw) (hu.inter hv) (meet_open ho hw ⟨x.fst,hb⟩ hn)
      (meet_open hu hv (hu'.mono inter_subset_right) hv'),
    fun t ht => hi ⟨mem_univ _,ht.2.1⟩,fun t ht => ht.1.1,?_,hdim,fun t ht ht' => he t ht ht'.2.2⟩⟩
  rintro t ⟨ht,hy⟩
  exact by_contra fun hh => ht.1.2 (subset_closure ⟨t,⟨hy,hh⟩,rfl⟩)

end ZilberPink.Coordinates
