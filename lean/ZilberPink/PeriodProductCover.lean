import ZilberPink.PeriodProductTests
import ZilberPink.SPArithmetic
import ZilberPink.SPSmooth

/-!
# Compact presentations with exact crossings are stable under products
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum Segre
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d e : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {x : X} {y : T}

theorem HasExactCrossingCover.segre (h : M.HasExactCrossingCover) (g : N.HasExactCrossingCover) :
    (M.segre N).HasExactCrossingCover := by
  obtain ⟨B,U,ho,hi,f,hf,hc,hs,he⟩ := h
  obtain ⟨D,V,hu,hj,l,hl,hd,ht,hv⟩ := g
  let C : ModelObj := ⟨_,_,B.M.segre D.M,B.M.smooth_segre D.M B.smooth D.smooth⟩
  let R := B.M.openPair D.M U V
  have hr : IsOpen R := (ho.preimage (B.M.regular_fst D.M).continuous).inter
    (hu.preimage (B.M.regular_snd D.M).continuous)
  let a : R → U := fun b => ⟨b.1.fst,b.2.1⟩
  let b : R → V := fun c => ⟨c.1.snd,c.2.2⟩
  let K := C.M.restrictOpen hr
  have hp : K.RegularInCharts C.M Subtype.val :=
    (show K.SameCoordinates C.M Subtype.val from
      fun t => ⟨1,one_ne_zero,(one_smul ℂ _).symm⟩).regular
  have ha : K.RegularInCharts (B.M.restrictOpen ho) a := (B.M.regular_fst D.M).comp hp
  have hb : K.RegularInCharts (D.M.restrictOpen hu) b := (B.M.regular_snd D.M).comp hp
  obtain ⟨u⟩ := hi.toNonempty
  obtain ⟨v⟩ := hj.toNonempty
  letI : Nonempty R := ⟨⟨⟨u.1,v.1⟩,u.2,v.2⟩⟩
  refine ⟨C,R,hr,hr.isOpenEmbedding_subtypeVal.irreducibleSpace,_,
    (hf.comp ha).segreMk (hl.comp hb),B.M.classicallyCompact_segre D.M hc hd,?_,?_⟩
  · intro p
    obtain ⟨s,hs'⟩ := hs p.fst
    obtain ⟨t,ht'⟩ := ht p.snd
    exact ⟨⟨⟨s.1,t.1⟩,s.2,t.2⟩,Product.ext hs' ht'⟩
  exact exact_of_tests fun t => (he.test B.smooth ho t.fst).product (hv.test D.smooth hu t.snd)

end
end ZilberPink.Coordinates.ProjectiveModel
