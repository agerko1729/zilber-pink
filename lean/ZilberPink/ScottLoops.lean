import ZilberPink.ScottCuts
import ZilberPink.ScottCircle
import ZilberPink.ScottStrips
import ZilberPink.InertiaMeridian

/-!
# Puncture meridians and the outer meridian from successive cut transitions
-/

namespace ZilberPink.Scott

open Set Function PathCover Energy.Hermitian Energy.Cut RiemannCover RiemannCover.Inertia
noncomputable section

variable {P : Finset ℂ} {z : punctured P} {A : Axis} {k : ℕ}
    {p : Fin k → ℂ} {B : Fin (k+1) → Loops z} {S T : Sheet (puncturedCover P z)}
    (ha : 0 < A.a.re) (hp : range p = P)
    (hs : S.region = A.safe P 1) (ht : T.region = A.safe P (-1))
    (hB : ∀ i u, Strip (A.x ∘ p) i (A.x u) → (puncturedCover P z).deck (B i) (S.lift u) = T.lift u)

include ha hp hs ht hB

theorem finite_loops {h : ℝ} (hh : 0 < h) (hm : StrictMono (A.x ∘ p))
    (hg : ∀ i j, i ≠ j → h ≤ |A.x (p i) - A.x (p j)|) (i : Fin k) :
    Meridian (some (p i)) (B i.succ * (B i.castSucc)⁻¹) := by
  let r := h/2
  have hr : 0 < r := half_pos hh
  have hr' : r < h := half_lt_self hh
  have hd (q : ℂ) (hq : q ∈ P) (hne : p i ≠ q) : h ≤ |A.x (p i) - A.x q| := by
    obtain ⟨j,rfl⟩ := show q ∈ range p from hp.symm ▸ hq
    exact hg i j fun e => hne (congrArg p e)
  have hu : finiteEnd (p i) h ⊆ punctured P := by
    intro q hq hbad
    have hn := sub_ne_zero.mp (norm_pos_iff.mp hq.1)
    have hd' := (hd q hbad hn.symm).trans (A.dx (p i) q)
    rw [dist_comm,dist_eq_norm] at hd'
    exact hq.2.not_ge hd'
  have hsafe (s t : ℝ) (hs' : s ≠ 0) (him : 0 ≤ s*(around (0:ℝ) r t).im) :
      around (p i) r t ∈ A.safe P s := by
    have he := EndAngle.around_norm (p i) hr t
    refine small_safe ha hs' hd (sub_ne_zero.mp (norm_pos_iff.mp (he.symm ▸ hr))) ?_ ?_
    · rwa [dist_eq_norm,he]
    rwa [← Complex.sub_im,around_sub]
  have hb : A.a.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq A.unit)
  obtain ⟨hl,hv⟩ := strip_adjacent (A.x ∘ p) hm hg (mul_pos ha hr) (by nlinarith) i
  obtain ⟨he,he'⟩ := around_crossings A (p i) hr
  refine ⟨h,r,hr,hr',hu,circle_label (punctured_rightDeck P z) (S := S) (T := T) ?_ ?_ ?_ ?_⟩
  · intro t h₁ h₂
    rw [hs]
    exact hsafe 1 t one_ne_zero (by simpa using Fricke.circle_upper 0 hr h₁ h₂)
  · intro t h₁
    rw [ht]
    exact hsafe (-1) t (by norm_num) (by simpa using Fricke.circle_lower 0 hr h₁)
  · exact hB _ _ (by rw [he]; exact hl)
  exact hB _ _ (by rw [he']; exact hv)

theorem infinity_loop : Meridian none (B (Fin.last k) * (B 0)⁻¹) := by
  obtain ⟨b,hb⟩ := (P.finite_toSet.image norm).bddAbove
  let R := max b 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (q : ℂ) (hq : q ∈ P) : ‖q‖ ≤ R := (hb (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  let r := R + (R+1)/A.a.re
  have hr : R < r := lt_add_of_pos_right _ (div_pos (by linarith) ha)
  have hr' := hR.trans hr
  have hu : infinityEnd R ⊆ punctured P := fun u hv hw => hv.not_ge (hbound u hw)
  have hsize : R < A.a.re * (r - R) := by
    unfold r
    rw [add_sub_cancel_left,mul_div_cancel₀ _ ha.ne']
    exact lt_add_one R
  have hx (i) : |A.x (p i)| ≤ R := (A.abs_x _).trans (hbound _ (show p i ∈ (P : Set ℂ) from hp ▸ mem_range_self i))
  have hs' (s t : ℝ) (hs₀ : |s| = 1) (him : 0 ≤ s*(around 0 r t).im) :
      around 0 r t ∈ A.safe P s := by
    refine large_safe ha hs₀ hbound ?_ him
    have he := EndAngle.around_norm 0 hr' t
    rw [sub_zero] at he
    rwa [he]
  obtain ⟨he,he'⟩ := around_crossings A 0 hr'
  have he₀ : A.x 0 = 0 := by simp [Axis.x]
  have he₁ : R < A.a.re*r := by nlinarith
  refine ⟨R,r,hR,hr,hu,circle_label (punctured_rightDeck P z) (S := S) (T := T) ?_ ?_ ?_ ?_⟩
  · intro t h₁ h₂
    rw [hs]
    exact hs' 1 t (by norm_num) (by simpa using Fricke.circle_upper 0 hr' h₁ h₂)
  · intro t h₁
    rw [ht]
    exact hs' (-1) t (by norm_num) (by simpa using Fricke.circle_lower 0 hr' h₁)
  · apply hB
    rw [he,he₀,zero_sub]
    exact strip_first _ fun i => (neg_lt_neg he₁).trans_le (abs_le.mp (hx i)).1
  apply hB
  rw [he',he₀,zero_add]
  exact strip_last _ fun i => ((abs_le.mp (hx i)).2).trans_lt he₁

end
end ZilberPink.Scott
