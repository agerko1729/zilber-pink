import ZilberPink.MultisectionIndex
import Mathlib.Topology.Homotopy.Product

/-!
# The kernel of the map on loops to a Segre product

The Segre topology is the algebraic product topology.
On complex points, pairing is continuous for the ordinary
product topology.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Segre Path.Homotopic.Quotient
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel Y m)

def segrePoints : C(M.Points × N.Points,(M.segre N).Points) where
  toFun t := (M.segre N).point ⟨M.value t.1,N.value t.2⟩
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t U hU
    let b : M.Points × N.Points → M.Product N := fun u => ⟨M.value u.1,N.value u.2⟩
    obtain ⟨i,hi⟩ := exists_nonzero (M.nonzero (M.value t.1))
    obtain ⟨j,hj⟩ := exists_nonzero (N.nonzero (N.value t.2))
    have hk : (M.segre N).rep (b t) (index i j) ≠ 0 := (M.segre_nonzero_iff N).mpr ⟨hi,hj⟩
    obtain ⟨W,hW,h⟩ := (((M.segre N).eventually_point_iff (b t) (· ∈ U)).mp hU).in_chart hk
    have ha := (M.continuousAt_chart hi).comp_of_eq (continuous_fst.continuousAt (x := t)) rfl
    have hb := (N.continuousAt_chart hj).comp_of_eq (continuous_snd.continuousAt (x := t)) rfl
    have ht : ContinuousAt (fun u => (M.segre N).chart (index i j) (b u)) t := by
      simp only [segre_chart]
      refine continuousAt_pi.mpr fun k => ?_
      exact ((continuous_apply (finProdFinEquiv.symm k).1).continuousAt.comp ha).mul
        ((continuous_apply (finProdFinEquiv.symm k).2).continuousAt.comp hb)
    have hl := (continuous_fst.tendsto t).eventually ((M.isOpen_points_chart i).mem_nhds hi)
    have hr := (continuous_snd.tendsto t).eventually ((N.isOpen_points_chart j).mem_nhds hj)
    exact (hl.and (hr.and (ht.tendsto.eventually hW))).mono fun u hu =>
      h (b u) ((M.segre_nonzero_iff N).mpr ⟨hu.1,hu.2.1⟩) hu.2.2

variable {A B D : ModelObj} {f : A.X → B.X} {g : A.X → D.X}
    (hf : A.M.RegularInCharts B.M f) (hg : A.M.RegularInCharts D.M g) (z : A.X)

theorem RegularInCharts.ker_segreMk :
    ((hf.segreMk hg).loops z).ker = (hf.loops z).ker ⊓ (hg.loops z).ker := by
  ext t
  obtain ⟨γ,hγ⟩ := mk_surjective t.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = t at hγ
  subst t
  change Path.Homotopic.Quotient.mk ((hf.segreMk hg).onPath γ) = Path.Homotopic.Quotient.refl _ ↔
    Path.Homotopic.Quotient.mk (hf.onPath γ) = Path.Homotopic.Quotient.refl _ ∧
    Path.Homotopic.Quotient.mk (hg.onPath γ) = Path.Homotopic.Quotient.refl _
  constructor
  · intro h
    let x := (B.M.segre D.M).point ⟨f z,g z⟩
    exact ⟨congrArg (fun u : Path.Homotopic.Quotient x x => u.map (B.M.regular_fst D.M).onPoints) h,
      congrArg (fun u : Path.Homotopic.Quotient x x => u.map (B.M.regular_snd D.M).onPoints) h⟩
  rintro ⟨h,h'⟩
  let x := (B.M.point (f z),D.M.point (g z))
  have he : Path.Homotopic.Quotient.mk ((hf.onPath γ).prod (hg.onPath γ)) = Path.Homotopic.Quotient.refl x := by
    rw [← Path.Homotopic.prod_lift,h,h']
    rfl
  exact congrArg (fun u : Path.Homotopic.Quotient x x => u.map (B.M.segrePoints D.M)) he

end
end ZilberPink.Coordinates.ProjectiveModel
