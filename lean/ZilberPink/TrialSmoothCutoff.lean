import ZilberPink.YDCutoffProfile
import ZilberPink.YDPositive

/-!
# A smooth plateau near an arbitrary compact planar truncation
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff


structure Plateau (D U : Set ℂ) where
  f : ℂ → ℝ
  smooth : ContDiff ℝ ∞ f
  range : ∀ z, f z ∈ Icc 0 1
  one : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, f y = 1
  compact : HasCompactSupport f
  inside : tsupport f ⊆ U

open Cutoff

theorem exists_plateau {B U : Set ℂ} (hc : IsCompact B) (hU : IsOpen U) (hu : B ⊆ U) :
    Nonempty (Plateau B U) := by
  rcases B.eq_empty_or_nonempty with h | h
  · subst B
    exact ⟨fun _ => 0,contDiff_const,by simp,by simp,by simp [HasCompactSupport],by simp⟩
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open hU hu
  obtain ⟨p,hp,hd,hn⟩ : ∃ p : ℂ → ℝ, support p = thickening r B ∧ ContDiff ℝ ∞ p ∧ range p ⊆ Icc 0 1 :=
    isOpen_thickening.exists_contDiff_support_eq
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h hd.continuous.continuousOn
  have hpos : 0 < p x := lt_of_le_of_ne (hn (mem_range_self x)).1
    (show p x ≠ 0 from hp.symm.subset (self_subset_thickening hr _ hx)).symm
  let a := p x/2
  let f := profile 0 a ∘ p
  have ha : 0 < a := half_pos hpos

  have hb : tsupport f ⊆ cthickening r B := by
    apply closure_minimal _ isClosed_cthickening
    intro y hy
    apply thickening_subset_cthickening _ _
    rw [← hp]
    exact fun hn => hy (profile_zero ha hn.le)
  refine ⟨f,(smooth_profile _ _).comp hd,fun _ => profile_mem _ _ _,?_,
    hc.cthickening.of_isClosed_subset (isClosed_tsupport _) hb,hb.trans hs⟩
  intro y hy
  have hle : a < p y := (half_lt_self hpos).trans_le (hmin hy)
  exact ((hd.continuous.tendsto y).eventually_const_lt hle).mono (fun _ h => profile_one ha h.le)

end
end ZilberPink.Energy.TrialSmooth
