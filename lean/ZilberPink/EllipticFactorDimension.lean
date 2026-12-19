import ZilberPink.BFGraph
import ZilberPink.UFImageDimension
import ZilberPink.SPDimension

/-!
# Dimension estimates for Segre powers and projections with a finite fiber
-/

namespace ZilberPink.Coordinates.ModelObj

open Set ProjectiveModel

variable (D B : ModelObj)

theorem dim_power (k : ℕ) :
    sdim (whole (D.power B k).X) = sdim (whole D.X) + k * sdim (whole B.X) := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,add_zero]; rfl
  | succ k ih =>
    change sdim (whole ((D.power B k).M.Product B.M)) = _
    rw [← (D.power B k).M.productVariety_whole B.M,(D.power B k).M.sdim_productVariety,ih]
    push_cast
    ring

theorem dim_le_of_finite_fiber {f : D.X → B.X} (hf : D.M.RegularInCharts B.M f)
    {Y : Subvariety D.X} {x : D.X} (hx : x ∈ (Y : Set D.X)) (h : (fiberIn f Y (f x)).Finite) :
    sdim Y ≤ sdim (whole B.X) := by
  letI := D.M.t1
  let A := fiberIn f Y (f x)
  letI : Finite A := h.to_subtype
  have hZ : point x ∈ maximalMembers (inside A) := by
    refine ⟨singleton_subset_iff.mpr ⟨hx,rfl⟩,fun C hC hlt => ?_⟩
    obtain ⟨b,hb⟩ := Cover.one_member C.isIrreducible (fun y : A => {y.val})
      (fun _ => isClosed_singleton) (fun y hy => ⟨⟨y,hC hy⟩,rfl⟩)
    have he : x = b.val := hb (hlt.le (show x ∈ (point x : Set D.X) from rfl))
    exact hlt.not_ge (fun _ hy => (show _ = b.val from hb hy).trans he.symm)
  have hi := hf.fiber_dim hZ
  rw [D.point_dim] at hi
  have hh := (sdim_strictMono B.smooth.1).monotone (le_whole (hf.imageClosure Y))
  omega

end ZilberPink.Coordinates.ModelObj
