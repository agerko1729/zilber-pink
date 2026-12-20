import ZilberPink.DominantOmissions

/-!
# Some complex bases cannot be dominated by any smooth arithmetic base
-/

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
