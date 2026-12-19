import ZilberPink.CharacterChangeHomotopy

/-!
# Coherence of changes close to the identity

The composed motion and the direct motion agree on
the deleted points. Their increments are close enough
to the identity to give a pointed homotopy.
-/

namespace ZilberPink.Energy.Characters.Change

open Set

variable {X Y Z : Plane} {e : Change X Y} {f : Change Y Z} {g : Change X Z}

theorem Small.increments (he : e.Small) (x y : ℂ) :
    ‖e.map x - e.map y - (x-y)‖ ≤ (1/16:ℝ)*‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => he.1 z) (fun z _ => he.2 z)
    (mem_univ y) (mem_univ x)

theorem Small.increments_trans (he : e.Small) (hf : f.Small) (x y : ℂ) :
    ‖(e.trans f).map x - (e.trans f).map y - (x-y)‖ ≤ (1/2:ℝ)*‖x-y‖ := by
  have h₁ := he.increments x y
  have h₂ := hf.increments (e.map x) (e.map y)
  have ht := norm_sub_norm_le (e.map x-e.map y) (x-y)
  have hh := norm_add_le (f.map (e.map x)-f.map (e.map y)-(e.map x-e.map y))
    (e.map x-e.map y-(x-y))
  rw [sub_add_sub_cancel] at hh
  change ‖f.map (e.map x) - f.map (e.map y) - (x-y)‖ ≤ _
  linarith [norm_nonneg (x-y)]

theorem loops_coherent (he : e.Small) (hf : f.Small) (hg : g.Small)
    (ho : EqOn (e.trans f).map g.map (X.P : Set ℂ)) : g.loops = e.loops.trans f.loops := by
  rw [← loops_trans]
  apply loops_eq_of_increments _ (he.increments_trans hf) ho.symm
  exact fun x y => (hg.increments x y).trans (by gcongr; norm_num)

theorem loops_eq_of_small {e' : Change X Y} (he : e.Small) (he' : e'.Small)
    (ho : EqOn e.map e'.map (X.P : Set ℂ)) : e.loops = e'.loops := by
  refine loops_eq_of_increments ?_ ?_ ho
  · exact fun x y => (he.increments x y).trans (by gcongr; norm_num)
  · exact fun x y => (he'.increments x y).trans (by gcongr; norm_num)

end ZilberPink.Energy.Characters.Change
