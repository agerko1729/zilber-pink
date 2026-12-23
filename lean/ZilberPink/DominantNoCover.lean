import ZilberPink.DominantArithmetic
import ZilberPink.SliceDominanceDense
import ZilberPink.DominantLegendre

/-!
# Some complex bases cannot be dominated by any smooth arithmetic base
-/

/-!
## Arithmetic equivariance and the existence of an open set of attained values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

theorem act (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (h : DiagonalBound B)
    (σ : ArithmeticAut) (x : A.X) : F.f (hA.act σ x) = hB.act σ (F.f x) := by
  have ht := F.defined_graph hA hB h
  have hu := ((A.M.stableOverAlgebraics_segre B.M hA hB).definedOverAlgebraics_iff_invariant F.graph.isClosed).mp ht σ
  have he := hu.subset (mem_image_of_mem _ (show F.pair x ∈ (F.graph : Set (A.product B).X) from
    (F.mem_graph _).mpr rfl))
  rw [A.M.act_segre B.M hA hB] at he
  exact (F.mem_graph _).mp he

theorem omitted_not_dense : closure ((range F.f)ᶜ) ≠ univ := by
  let S := (range F.f)ᶜ
  have he := F.regular.imageClosure_whole F.dense
  intro h
  have hk := F.regular.subset_closed_of_dense_image (whole A.X) (H:=S) (by rw [he]; exact subset_univ _)
    (by rw [h]; exact subset_univ _) isClosed_empty (fun x hx => (hx.2 (mem_range_self x)).elim)
  exact hk (mem_univ (Classical.arbitrary A.X))

end DominantMap
end
end ZilberPink.Coordinates

/-!
## A dominant regular map to the Legendre line from an arithmetic base omits only algebraic values
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Factors

variable {A : ModelObj} (F : DominantMap A line)

theorem finite_omitted : ((range F.f)ᶜ).Finite := by
  have hc : IsClosed (closure ((range F.f)ᶜ) : Set (Space twice)) := isClosed_closure
  exact ((CofiniteTopology.isClosed_iff.mp hc).resolve_left F.omitted_not_dense).subset subset_closure

theorem algebraic_omitted (hA : A.M.StableOverAlgebraics) (y : line.X) (hy : y ∉ range F.f) :
    IsAlgebraic ℚ (coord y) := by
  have ht (σ : ArithmeticAut) : stable_line.act σ y ∉ range F.f := by
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (hA.act σ).surjective x
    rw [F.act hA stable_line PeriodSquare.diagonal_bound σ] at hx
    exact hy ⟨z,(stable_line.act σ).injective hx⟩
  apply algebraic_of_finite_orbit
  apply ((finite_omitted F).image coord).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,ht σ,congrFun (values_axis_act σ y) 0⟩

theorem transcendental_attained (hA : A.M.StableOverAlgebraics) {t : ℂ} (ht : Transcendental ℚ t) :
    ∃ x, coord (F.f x) = t := by
  have hn : t ∉ twice := by
    simp only [twice,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact ht isAlgebraic_zero
    exact ht isAlgebraic_one
  let y := of t hn
  have he : y ∈ range F.f := by
    by_contra h
    exact ht (algebraic_omitted F hA y h)
  obtain ⟨x,hx⟩ := he
  exact ⟨x,congrArg coord hx⟩
end
end ZilberPink.Legendre

/-! ## Deleting a transcendental parameter -/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Factors

namespace ExtraPuncture

abbrev base (t : ℂ) : ModelObj := ⟨Space (insert t twice),2,model _,smooth _⟩

def inclusion (t : ℂ) (x : (base t).X) : line.X :=
  of (coord x) (fun h => coord_notMem x (Finset.mem_insert_of_mem h))

theorem regular (t : ℂ) : (base t).M.RegularInCharts line.M (inclusion t) := by
  have hs : (base t).M.SameCoordinates line.M (inclusion t) :=
    fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  exact hs.regular

theorem dense (t : ℂ) : DenseRange (inclusion t) := by
  have hi : Injective (inclusion t) := fun _ _ he => coord_injective (congrArg (fun w : line.X => coord w) he)
  let Y := (regular t).imageClosure (whole (base t).X)
  have hd : sdim Y = 1 := ((regular t).sdim_imageClosure_eq_of_injOn _ hi.injOn).trans (sdim_whole _)
  have he : Y = whole line.X := by
    by_contra hn
    have hh := sdim_strictMono line.smooth.1 (lt_of_le_of_ne (le_whole Y) hn)
    rw [hd,show sdim (whole line.X) = 1 from sdim_whole _] at hh
    exact lt_irrefl _ hh
  have hz := congrArg (fun Z : Subvariety line.X => (Z : Set line.X)) he
  change closure (inclusion t '' univ) = univ at hz
  exact dense_iff_closure_eq.mpr (by rwa [image_univ] at hz)

theorem no_dominant {t : ℂ} (ht : Transcendental ℚ t) (A : ModelObj) (hA : A.M.StableOverAlgebraics) :
    IsEmpty (DominantMap A (base t)) := by
  refine ⟨fun F => ?_⟩
  let G : DominantMap A line := ⟨_,(regular t).comp F.regular,(dense t).comp F.dense (regular t).continuous⟩
  obtain ⟨x,hx⟩ := transcendental_attained G hA ht
  change coord (F.f x) = t at hx
  exact coord_notMem (F.f x) (by rw [hx]; exact Finset.mem_insert_self ..)

end ExtraPuncture
end
end ZilberPink.Legendre
