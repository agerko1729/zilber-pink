import ZilberPink.CharacterChange

/-!
# Homotopies relative to the basepoint

A continuous deformation of two pointed changes,
remaining in the punctured domain and fixing the
image of the basepoint, gives the same map on loops.
-/

namespace ZilberPink.Energy.Characters.Change

open Set PathCover unitInterval

variable {X Y : Plane} {e f : Change X Y}

theorem loops_eq_of_homotopy {H : I × ℂ → ℂ} (hc : Continuous H)
    (hm : ∀ t, MapsTo (fun z => H (t,z)) (punctured X.P) (punctured Y.P))
    (h₀ : ∀ z, H (0,z) = e.map z) (h₁ : ∀ z, H (1,z) = f.map z)
    (hw : ∀ t, H (t,X.w.val) = Y.w.val) : e.loops = f.loops := by
  apply loops_ext
  intro γ
  rw [loops_apply,loops_apply]
  let K : (e.onPath γ).Homotopy (f.onPath γ) :=
    { toFun := fun p => ⟨H (p.1,(γ p.2).val),hm p.1 (γ p.2).property⟩
      continuous_toFun := (hc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun t => Subtype.ext (h₀ (γ t).val)
      map_one_left := fun t => Subtype.ext (h₁ (γ t).val)
      prop' := by
        intro t s hs
        have hh : γ s = X.w := by
          rcases hs with h | h
          · rw [h,γ.source]
          · rw [mem_singleton_iff.mp h,γ.target]
        apply Subtype.ext
        change H (t,(γ s).val) = e.map (γ s).val
        rw [hh,hw,e.center] }
  exact Path.Homotopic.Quotient.eq.mpr ⟨K⟩

theorem loops_eq_of_increments
    (he : ∀ x y, ‖e.map x - e.map y - (x-y)‖ ≤ (1/2:ℝ)*‖x-y‖)
    (hf : ∀ x y, ‖f.map x - f.map y - (x-y)‖ ≤ (1/2:ℝ)*‖x-y‖)
    (ho : EqOn e.map f.map (X.P : Set ℂ)) : e.loops = f.loops := by
  let H := fun w : I × ℂ => (1-(w.1:ℝ)) • e.map w.2 + (w.1:ℝ) • f.map w.2
  have hc : Continuous H := by unfold H; fun_prop
  have fix (t : I) (z : ℂ) (hz : e.map z = f.map z) : H (t,z) = e.map z := by
    change (1-(t:ℝ)) • e.map z + (t:ℝ) • f.map z = _
    rw [← hz,← add_smul,sub_add_cancel,one_smul]
  refine loops_eq_of_homotopy hc ?_ (fun z => by simp [H]) (fun z => by simp [H])
    (fun t => (fix t _ (e.center.trans f.center.symm)).trans e.center)
  intro t x hx
  rw [← e.image]
  let y := e.map.symm (H (t,x))
  refine ⟨y,?_,e.map.apply_symm_apply _⟩
  intro hy
  have hh : H (t,x) = H (t,y) := (e.map.apply_symm_apply _).symm.trans (fix t y (ho hy)).symm
  let u := e.map x - e.map y - (x-y)
  let v := f.map x - f.map y - (x-y)
  have h : (1-(t:ℝ)) • u + (t:ℝ) • v = y-x := by
    dsimp only [H,u,v] at hh ⊢
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at hh ⊢
    linear_combination hh
  have ht := norm_add_le ((1-(t:ℝ)) • u) ((t:ℝ) • v)
  rw [h,norm_sub_rev y x,norm_smul,norm_smul,Real.norm_of_nonneg t.2.1,
    Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)] at ht
  have hu : ‖u‖ ≤ (1/2:ℝ)*‖x-y‖ := he x y
  have hv : ‖v‖ ≤ (1/2:ℝ)*‖x-y‖ := hf x y
  have hxy : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp (by
    nlinarith only [ht,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr t.2.2),mul_le_mul_of_nonneg_left hv t.2.1]))
  exact hx (hxy.symm ▸ hy)

end ZilberPink.Energy.Characters.Change
