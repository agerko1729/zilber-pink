import ZilberPink.SpreadProduct
import ZilberPink.ArithmeticSpreadDimension

/-!
# One parameter for the source, its marked point and collision tests

The ambient projective space and its square suffice. The
parameter carries a copy of the marked point in its last factor.
-/

namespace ZilberPink.Coordinates.Spread

open Set ProjectiveModel

variable (A : ModelObj) (z : A.X)

structure Data where
  P : Parameter
  mark : P.D.X → A.ambient.X
  regular : P.D.M.RegularInCharts A.ambient.M mark
  equivariant : ∀ σ t, mark (P.stable.act σ t) = A.ambient_stable.act σ (mark t)
  center : mark P.b = A.intoAmbient z
  H : Set (P.D.M.Product A.ambient.M)
  U : Set (P.D.M.Product A.ambient.M)
  closedH : IsClosed H
  openU : IsOpen U
  stableH : ∀ σ, MapsTo ((P.D.M.stableOverAlgebraics_segre A.ambient.M P.stable A.ambient_stable).act σ) H H
  stableU : ∀ σ, MapsTo ((P.D.M.stableOverAlgebraics_segre A.ambient.M P.stable A.ambient_stable).act σ) U U
  fiber : ∀ t, Product.mk P.b t ∈ U ∩ H ↔ t ∈ range A.intoAmbient
  pairs : ∀ (j : Fin A.n) (q : Fin (Order.height (whole A.X)).toNat → Fin A.n),
    P.Codes (pairCondition A.ambient A.ambient_stable (range A.intoAmbient) j q)

theorem exists_data : Nonempty (Data A z) := by
  obtain ⟨U,H,hu,hh,he⟩ := A.isLocallyClosed_range_intoAmbient
  let C : Condition := ⟨A.ambient,A.ambient_stable,H,hh⟩
  let D : Condition := ⟨A.ambient,A.ambient_stable,Uᶜ,hu.isClosed_compl⟩
  let f := fun t : Fin A.n × (Fin (Order.height (whole A.X)).toNat → Fin A.n) =>
    pairCondition A.ambient A.ambient_stable (range A.intoAmbient) t.1 t.2
  obtain ⟨P,hP⟩ := exists_parameter (((finite_range f).insert D).insert C)
  let Q : Parameter := ⟨A.ambient,A.ambient_stable,A.ambient_projective.classicallyCompact,A.intoAmbient z⟩
  let S := P.product Q
  have hs : ∀ t ∈ insert C (insert D (range f)), S.Codes t := fun t ht => P.product_codes_left Q (hP t ht)
  obtain ⟨L,hL,hiL,hfL⟩ := hs C (mem_insert _ _)
  obtain ⟨B,hB,hiB,hfB⟩ := hs D (mem_insert_of_mem _ (mem_insert _ _))
  let M := S.D.M.stableOverAlgebraics_segre A.ambient.M S.stable A.ambient_stable
  refine ⟨⟨S,Product.snd,P.D.M.regular_snd A.ambient.M,?_,rfl,L,Bᶜ,hL,hB.isOpen_compl,
    hiL,M.mapsTo_compl hiB,?_,?_⟩⟩
  · exact fun σ t => congrArg Product.snd (P.D.M.act_segre Q.D.M P.stable Q.stable σ t)
  · intro t
    rw [he]
    change (Product.mk S.b t ∉ B ∧ Product.mk S.b t ∈ L) ↔ t ∈ U ∧ t ∈ H
    change ∀ t, Product.mk S.b t ∈ B ↔ t ∉ U at hfB
    change ∀ t, Product.mk S.b t ∈ L ↔ t ∈ H at hfL
    rw [hfB,hfL,not_not]
  exact fun j q => hs _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨(j,q),rfl⟩))

end ZilberPink.Coordinates.Spread
