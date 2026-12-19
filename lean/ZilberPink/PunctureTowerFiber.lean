import ZilberPink.PunctureTowerRoots
import ZilberPink.PunctureTowerLoops
import ZilberPink.RelativePuncturesVertical

/-!
# Injectivity of the vertical punctured line

A nullhomotopy of a vertical loop projects to a square
of good configurations. Retract the square to the starting
fiber, preserving the section on the other three edges.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Coordinates unitInterval Path.Homotopic.Quotient

variable {n : ℕ} {U : Set (Vec n)} {f : Polynomial (Poly n)} (hm : f.Monic) (x : U)

theorem reflects_vertical (hg : U ⊆ good f) :
    ReflectsAt (tubeFiber (k := 0) U hm x) (fiberPoint hm x.val) := by
  intro α hα
  obtain ⟨G⟩ : (α.map (tubeFiber (k := 0) U hm x).continuous).Homotopic
      (Path.refl (tubeSection (k := 0) U hm x)) := Path.Homotopic.Quotient.eq.mp hα
  let u := fun p : I × I => Fin.tail (G p).val
  let w := fun p : I × I => (G p).val 0
  have hu : Continuous u := continuous_pi fun i => (continuous_apply i.succ).comp (continuous_subtype_val.comp G.continuous)
  have hw : Continuous w := (continuous_apply _).comp (continuous_subtype_val.comp G.continuous)
  have hx (t) : u (0,t) = x.val := by unfold u; rw [G.apply_zero]; rfl
  have hw' (p) : w p ∈ punctured (roots f (u p)) :=
    (mem_region hm).mp (by rw [show Fin.cons (w p) (u p) = (G p).val from Fin.cons_self_tail _]; exact (G p).property.2)
  obtain ⟨H,hH,he⟩ := retract_roots hm hu (fun t => hg (G t).property.1) hx
  have hb (p : I × I) (hp : G p = tubeSection (k := 0) U hm x) :
      H (p,w p) = (fiberPoint hm x.val).val := by
    have hh : w p = sectionValue f (u p) := by unfold w u; rw [hp]; rfl
    rw [hh]
    exact (he p).1
  let F : α.Homotopy (Path.refl (fiberPoint hm x.val)) :=
    { toFun := fun p => ⟨H (p,w p),(he p).2 _ (hw' p)⟩
      continuous_toFun := (H.continuous.comp (continuous_id.prodMk hw)).subtype_mk _
      map_zero_left := fun t => by
        apply Subtype.ext
        change H ((0,t),w (0,t)) = (α t).val
        rw [hH]
        unfold w
        rw [G.apply_zero]
        rfl
      map_one_left := fun t => Subtype.ext (hb (1,t) (G.apply_one t))
      prop' := by
        intro s t ht
        change (⟨_,_⟩ : punctured (roots f x.val)) = α t
        rcases ht with ht | ht
        · subst t
          rw [α.source]
          exact Subtype.ext (hb (s,0) (G.source s))
        rw [mem_singleton_iff] at ht
        subst t
        rw [α.target]
        exact Subtype.ext (hb (s,1) (G.target s)) }
  exact Path.Homotopic.Quotient.eq.mpr ⟨F⟩

end ZilberPink.PathCover.PolynomialOpen
