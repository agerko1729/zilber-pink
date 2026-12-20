import ZilberPink.HeckeExcessEdge
import ZilberPink.HeckeExcessReturn
import Mathlib.Analysis.Complex.Convex

/-!
# Freeing one coordinate at a modular boundary
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter Function Set Coordinates Complex
open scoped Topology
noncomputable section
variable {T : Mat 2} {x z : ℂ}

theorem backward (ht : T.det ≠ 0) (hd : den T z ≠ 0) : run T⁻¹ (run T z) = z :=
  run_eq (run_matches hd).inverse (inv_det ht)

theorem forward (ht : T.det ≠ 0) (hd : den T⁻¹ z ≠ 0) : Matches T (run T⁻¹ z) z := by
  have hh := (run_matches hd).inverse
  rwa [Matrix.nonsing_inv_nonsing_inv T (isUnit_iff_ne_zero.mpr ht)] at hh

variable {I : Type} {M : I → Mat 2} {s : Finset I} {i : I}

theorem collar (hx : x ∈ region M s) (hz : z ∈ closure (component M s x))
    (hi : i ∈ s) (ht : (M i).det ≠ 0) (hd : den (M i) z ≠ 0)
    (hu : ∀ j ∈ s, j ≠ i → z ∈ upper (M j)) :
    ∀ᶠ w in 𝓝 (run (M i) z), 0 < w.im → run (M i)⁻¹ w ∈ component M s x := by
  classical
  let T := M i
  let C := component M s x
  let v := run T z
  have h₀ : run T⁻¹ v = z := backward ht hd
  have hd' : den T⁻¹ v ≠ 0 := (run_matches hd).inverse.denom_ne (inv_det ht)
  have he : ∀ᶠ w in 𝓝 v, den T⁻¹ w ≠ 0 ∧ run T⁻¹ w ∈ region M (s.erase i) := by
    apply (den_open hd').and
    apply (regular hd').continuousAt.eventually
    rw [h₀]
    exact (open_region M (s.erase i)).mem_nhds (fun j hj => hu _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp he
  let U := Metric.ball v r ∩ {w : ℂ | 0 < w.im}
  let A := run T⁻¹ '' U
  have hg : IsPreconnected A :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (fun w hw => (regular (hb hw.1).1).continuousAt.continuousWithinAt)
  have hA : A ⊆ region M s := by
    rintro _ ⟨w,hw,rfl⟩ j hj
    by_cases h : j = i
    · subst j
      have h' := forward ht (hb hw.1).1
      exact ⟨h'.denom_ne ht,by rw [run_eq h' ht]; exact hw.2⟩
    exact (hb hw.1).2 _ (Finset.mem_erase.mpr ⟨h,hj⟩)
  have hc : C ⊆ region M s := connectedComponentIn_subset _ _
  have hm : (C ∩ A).Nonempty := by
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      ((regular hd).continuousAt.eventually (Metric.ball_mem_nhds v hr))).exists
    have h := hc hy _ hi
    exact ⟨y,hy,run T y,⟨hy',h.2⟩,backward ht h.1⟩
  have hp := IsPreconnected.union' hm isPreconnected_connectedComponentIn hg
  have hsub : C ∪ A ⊆ C := hp.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx)) (union_subset hc hA)
  filter_upwards [Metric.ball_mem_nhds v hr] with w hw hw'
  exact hsub (Or.inr ⟨w,⟨hw,hw'⟩,rfl⟩)

theorem free_coordinate {f : ℂ → ℂ} (hf : CM.Modular f) (hx : x ∈ region M s) (hz : z ∈ closure (component M s x))
    (hi : i ∈ s) (ht : (M i).det ≠ 0) (hd : den (M i) z ≠ 0) (hr : (run (M i) z).im = 0)
    (hu : ∀ j ∈ s, j ≠ i → z ∈ upper (M j)) {b : ℂ} (hb : 0 < b.im)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (insert z (component M s x)))
    (he : ∀ t ∈ component M s x, f (run (M i) t) = f b → g t = 0) :
    ∀ᶠ t in 𝓝 x, g t = 0 := by
  let T := M i
  let v := run T z
  have h₀ : run T⁻¹ v = z := backward ht hd
  have hd' : den T⁻¹ v ≠ 0 := (run_matches hd).inverse.denom_ne (inv_det ht)
  have hh := (hg z (mem_insert ..)).comp_of_eq (regular hd') h₀
  have hl := (den_open hd').and (collar hx hz hi ht hd hu)
  have hfr : ∃ᶠ w in 𝓝[≠] v, (g ∘ run T⁻¹) w = 0 := by
    refine ((hf.recurrence hb hr).and_eventually (hl.filter_mono nhdsWithin_le_nhds)).mono fun w hw => ?_
    apply he _ (hw.2.2 hw.1.1)
    rw [run_eq (forward ht hw.2.1) ht]
    exact hw.1.2
  have he' : ∀ᶠ t in 𝓝 z, g t = 0 := by
    filter_upwards [(regular hd).continuousAt.eventually (hh.frequently_zero_iff_eventually_zero.mp hfr),
      den_open hd] with t ht' ht''
    simpa only [comp_apply,T,backward ht ht''] using ht'
  have hp : IsPreconnected (component M s x) := isPreconnected_connectedComponentIn
  have hconn := hp.subset_closure (subset_insert z _) (insert_subset hz subset_closure)
  have ha := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn (mem_insert ..) he'
  filter_upwards [(open_region M s).connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with t ht
  exact ha (mem_insert_of_mem z ht)

end
end ZilberPink.Legendre.HeckeExcess
