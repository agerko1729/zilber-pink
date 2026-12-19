import ZilberPink.ExtendedSheets
import ZilberPink.SheetSeparation
import ZilberPink.SheetProduct

/-!
# Local equations for the image and for multiple sheets

Finitely many linear forms separate any given vector from
all distinct entries of a fiber. Their monic products cut
out the image. On the image, all vertical derivatives vanish
precisely where the point occurs more than once.
-/

namespace ZilberPink

open Set Filter ComplexGerms
open scoped Topology

theorem ComplexGerms.ZerosAt.iInter {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Finite I] {A : I → Set E} {x : E} (h : ∀ i, ZerosAt (A i) x) :
    ZerosAt (⋂ i, A i) x := by
  classical
  letI := Fintype.ofFinite I
  choose F ha he using h
  refine ⟨Finset.univ.biUnion F, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
    exact ha i f hi
  filter_upwards [eventually_all.mpr he] with y hy
  simp only [mem_iInter, hy]
  constructor
  · intro H f hf
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
    exact H i f hi
  · exact fun H i f hf => H f (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hf⟩)

namespace Coordinates.ExtendedSheets

variable {n k : ℕ} {S : Set (Vec n)} {x : Vec n} {π : Vec n →L[ℂ] Vec k} (L : ExtendedSheets S x π)

theorem analytic_product {u : Vec k} (hu : u ∈ L.U) (l : Vec n →L[ℂ] ℂ) (z : ℂ) :
    AnalyticAt ℂ (sheetProduct L.G l) (u, z) := by
  obtain ⟨e, _, hc⟩ := L.exists_reordering u hu
  let H := fun i t => L.G (e t i) t
  have hm : OrbitSymmetric.BoundedMoments H u := by
    intro b
    apply (L.analytic_moments (fun j => (b j).val) u hu).congr
    exact .of_forall fun t => (Equiv.sum_comp (e t) (fun i => ∏ j, L.G i t j ^ (b j).val)).symm
  apply (analytic_sheetProduct H l hc hm z).congr
  exact .of_forall fun p => Equiv.prod_comp (e p.1) (fun i => p.2 - l (L.G i p.1))

theorem eventually_chart : ∀ᶠ y in 𝓝 x, y ∈ L.V ∧ π y ∈ L.U :=
  Filter.inter_mem (L.open_V.mem_nhds L.center_V) (π.continuous.continuousAt (L.open_U.mem_nhds L.center_U))

private theorem index {y : Vec n} (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U) :
    ∃ i, L.G i (π y) = y := by
  change y ∈ range (fun i => L.G i (π y))
  rw [← L.covers _ hu]
  exact ⟨hy, rfl⟩

include L in
theorem zerosAt : ZerosAt S x := by
  obtain ⟨F, hF⟩ := exists_finite_separators n L.N
  let f := fun (l : ↥F) y => sheetProduct L.G l.val (π y, l.val y)
  have hf (l : ↥F) : AnalyticAt ℂ (f l) x :=
    (L.analytic_product L.center_U l.val (l.val x)).comp_of_eq
      ((π.analyticAt x).prod (l.val.analyticAt x)) rfl
  apply (ZerosAt.iInter (fun l => ZerosAt.zero (hf l))).congr
  filter_upwards [L.eventually_chart] with y hy
  simp only [mem_iInter, mem_setOf_eq, f, sheetProduct_zero_iff]
  constructor
  · intro h
    obtain ⟨l, hl, hs⟩ := hF y (fun i => L.G i (π y))
    obtain ⟨i, hi⟩ := h ⟨l, hl⟩
    exact (hs i hi).symm ▸ (L.mem_fiber hy.2 i).1.1
  · intro h l
    obtain ⟨i, hi⟩ := L.index ⟨h, hy.1⟩ hy.2
    exact ⟨i, congrArg _ hi.symm⟩

theorem multipleAt : ZerosAt {y ∈ S | ¬ ∃! i, L.G i (π y) = y} x := by
  obtain ⟨F, hF⟩ := exists_finite_separators n L.N
  let f := fun (l : ↥F) y => sheetDerivative L.G l.val (π y, l.val y)
  have hf (l : ↥F) : AnalyticAt ℂ (f l) x :=
    (analytic_sheetDerivative _ _ (L.analytic_product L.center_U l.val (l.val x))).comp_of_eq
      ((π.analyticAt x).prod (l.val.analyticAt x)) rfl
  apply (L.zerosAt.inter (ZerosAt.iInter (fun l => ZerosAt.zero (hf l)))).congr
  filter_upwards [L.eventually_chart] with y hy
  simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
  constructor
  · rintro ⟨h, ht⟩
    refine ⟨h, ?_⟩
    rintro ⟨i, hi, he⟩
    obtain ⟨l, hl, hs⟩ := hF y (fun i => L.G i (π y))
    apply (sheetDerivative_ne_zero_iff _ _ (L.analytic_product hy.2 l (l y)) i
      (congrArg l hi.symm)).mpr (fun j hj => he j (hs j hj).symm) (ht ⟨l, hl⟩)
  · rintro ⟨h, ht⟩
    refine ⟨h, fun l => ?_⟩
    by_contra hh
    obtain ⟨i, hi⟩ := L.index ⟨h, hy.1⟩ hy.2
    have hu := (sheetDerivative_ne_zero_iff _ _ (L.analytic_product hy.2 l.val (l.val y)) i
      (congrArg l.val hi.symm)).mp hh
    exact ht ⟨i, hi, fun j hj => hu j (congrArg _ hj.symm)⟩

end Coordinates.ExtendedSheets
end ZilberPink
