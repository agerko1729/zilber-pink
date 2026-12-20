import ZilberPink.EllipticFactorDimension

/-!
# Dense tuples and finite fibers of regular projections
-/

namespace ZilberPink.Coordinates.ModelObj

open Set ProjectiveModel

variable (D B : ModelObj)

theorem image_dimension_of_finite_fiber {f : D.X → B.X} (hf : D.M.RegularInCharts B.M f)
    {Y : Subvariety D.X} {x : D.X} (hx : x ∈ (Y : Set D.X)) (h : (fiberIn f Y (f x)).Finite) :
    sdim (hf.imageClosure Y) = sdim Y := by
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
  exact le_antisymm (hf.sdim_imageClosure_le Y) (by omega)

theorem dense_slots {T : Set B.X} (ht : Dense T) (k : ℕ) :
    Dense {x : (D.power B k).X | ∀ j, D.slot B k j x ∈ T} := by
  induction k with
  | zero => exact fun _ => subset_closure fun j => Fin.elim0 j
  | succ k ih =>
    let E := D.power B k
    let U := {x : (D.power B (k+1)).X | ∀ j, D.slot B (k+1) j x ∈ T}
    have hh (x : E.X) (hx : ∀ j, D.slot B k j x ∈ T) (y : B.X) : Product.mk x y ∈ closure U := by
      refine map_mem_closure (E.M.regular_mk_left B.M x).continuous (ht y) ?_
      intro t ht' j
      exact Fin.cases ht' (fun i => hx i) j
    rintro ⟨x,y⟩
    change Product.mk x y ∈ closure U
    have h := map_mem_closure (E.M.regular_mk_right B.M y).continuous (ih x) (fun w hw => hh w hw y)
    exact closure_minimal Subset.rfl isClosed_closure h

end ZilberPink.Coordinates.ModelObj
