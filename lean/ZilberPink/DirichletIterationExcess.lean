import ZilberPink.DirichletWeightedAdjoint

/-!
# Integrated excess of a sequence of bounded competitors
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {W V : Set ℂ} {B C ε : ℝ} {f : ℕ → ℂ → ℝ}

def excess (f : ℂ → ℝ) (B : ℝ) (x : ℂ) := max (f x - B) 0

theorem continuousOn_excess {g : ℂ → ℝ} (h : ContinuousOn g W) (b : ℝ) : ContinuousOn (excess g b) W :=
  (show Continuous (fun x : ℝ => max (x-b) 0) from (continuous_id.sub continuous_const).max continuous_const).comp_continuousOn h

theorem excess_le {g : ℂ → ℝ} (x : ℂ) : g x ≤ B + excess g B x :=
  (sub_le_iff_le_add').mp (le_max_left _ _)

theorem excess_smaller (hW : IsCompact W) (hf : ∀ n, ContinuousOn (f n) W)
    (hC : ∀ n x, x ∈ W → f n x ≤ C) (h : ∀ x ∈ W, ∀ᶠ n in atTop, f n x ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in W, excess (f n) B x) ≤ ε := by
  have hs (n : ℕ) : ContinuousOn (excess (f n) B) W := continuousOn_excess (hf n) B
  have ht : Tendsto (fun n => ∫ x in W, excess (f n) B x) atTop (𝓝 (∫ _ in W, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max (C-B) 0)
      (fun n => (hs n).aestronglyMeasurable hW.isClosed.measurableSet) (integrableOn_const hW.measure_ne_top) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hW.isClosed.measurableSet] with x hx
      rw [excess,Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub_right (hC n x hx) B) le_rfl
    filter_upwards [ae_restrict_mem hW.isClosed.measurableSet] with x hx
    exact tendsto_const_nhds.congr' ((h x hx).mono fun _ hy => (max_eq_right (sub_nonpos.mpr hy)).symm)
  rw [integral_zero] at ht
  exact (ht.eventually (eventually_lt_nhds hε)).mono fun _ hh => hh.le

theorem eventual_integral (hW : IsCompact W) (hf : ∀ n, ContinuousOn (f n) W)
    (hC : ∀ n x, x ∈ W → f n x ≤ C) (h : ∀ x ∈ W, ∀ᶠ n in atTop, f n x ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in W, f n x) ≤ volume.real W*B + ε := by
  filter_upwards [excess_smaller hW hf hC h hε] with n hn
  have hi : IntegrableOn (excess (f n) B) W :=
    (continuousOn_excess (hf n) B).integrableOn_compact hW
  have hb : IntegrableOn (fun _ : ℂ => B) W := integrableOn_const hW.measure_ne_top
  calc
    _ ≤ ∫ x in W, B + excess (f n) B x := setIntegral_mono_on ((hf n).integrableOn_compact hW)
      (hb.add hi) hW.isClosed.measurableSet (fun _ _ => excess_le _)
    _ ≤ _ := by rw [integral_add hb hi,setIntegral_const,smul_eq_mul]; exact add_le_add le_rfl hn

theorem eventual_translates (hW : IsCompact W) (hV : IsCompact V) (hf : ∀ n, Continuous (f n))
    (hC : ∀ n x, f n x ≤ C) (hout : ∀ n x, x ∉ V → f n x ≤ B)
    (h : ∀ x ∈ V, ∀ᶠ n in atTop, f n x ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : ℂ, (∫ x in W, f n (x+a)) ≤ volume.real W*B + ε := by
  filter_upwards [excess_smaller hV (fun n => (hf n).continuousOn) (fun n x _ => hC n x) h hε] with n hn a
  let g := excess (f n) B
  have hg : Continuous g := ((hf n).sub continuous_const).max continuous_const
  have h0 (x : ℂ) (hx : x ∉ V) : g x = 0 := max_eq_right (sub_nonpos.mpr (hout n x hx))
  have hi : Integrable g := hg.integrable_of_hasCompactSupport
    (hV.of_isClosed_subset (isClosed_tsupport g)
      (closure_minimal (fun x hx => by_contra fun hy => hx (h0 x hy)) hV.isClosed))
  have ha := hi.comp_add_right a
  have ht : (∫ x in W, g (x+a)) ≤ ε := by
    calc
      _ ≤ ∫ x, g (x+a) := setIntegral_le_integral ha (.of_forall fun _ => le_max_right _ _)
      _ = ∫ x in V, g x := by rw [integral_add_right_eq_self,setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      _ ≤ _ := hn
  have hb : IntegrableOn (fun _ : ℂ => B) W := integrableOn_const hW.measure_ne_top
  have hfi : IntegrableOn (fun x => f n (x+a)) W :=
    ((hf n).comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hW
  calc
    _ ≤ ∫ x in W, B + g (x+a) := setIntegral_mono_on hfi (hb.add ha.integrableOn)
      hW.isClosed.measurableSet (fun _ _ => excess_le _)
    _ ≤ _ := by rw [integral_add hb ha.integrableOn,setIntegral_const,smul_eq_mul]; exact add_le_add le_rfl ht

end
end ZilberPink.Energy.Dirichlet.Weighted
