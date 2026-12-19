import ZilberPink.ACHOrthogonal
import Mathlib.Analysis.Analytic.Order

/-!
# A local maximum from the first nonzero horizontal jet

After normalization the variable part lies strictly below a
specified level in the central coordinates. Its derivative stays
at most one level below that level in the moving coordinates.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker Filter
open scoped Topology

variable {r k : ℕ} {w L : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {x : ℂ}

private theorem cancel_at_center {g : ℂ → ℂ} {n : ℕ} (hg : ContinuousAt g x)
    (hz : ∀ᶠ t in 𝓝 x, (t-x)^n * g t = 0) : g x = 0 := by
  by_contra hn
  obtain ⟨t,⟨ht,hg⟩,hne⟩ := (((hz.and (hg.eventually_ne hn)).filter_mono
    (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) hg ht

variable {f : ℂ → Rows r k → ℂ} {A : ℂ → Matrix (Rows r k) (Rows r k) ℂ}

private theorem leading {g : ℂ → Rows r k → ℂ} {n : ℕ} (hn : 0 < n) (hg : AnalyticAt ℂ g x)
    (he : (fun t => f t - f x) =ᶠ[𝓝 x] fun t => (t-x)^n • g t)
    (hA : ContinuousAt A x) (hx : A x = 1)
    (hl : ∀ᶠ t in 𝓝 x, ∀ s, L ≤ level a s → f t s = f x s)
    (hd : ∀ᶠ t in 𝓝 x, ∀ s, level a s < L-1 → (A t).mulVec (deriv f t) s = 0) :
    OnLevel a (L-1) (g x) := by
  intro s hs
  by_cases hi : L ≤ level a s
  · apply cancel_at_center (n := n) ((continuous_apply s).continuousAt.comp hg.continuousAt)
    filter_upwards [hl,he] with t ht he
    exact (congrFun he.symm s).trans (sub_eq_zero.mpr (ht s hi))
  let V := fun t => (t-x) • deriv g t + (n:ℂ) • g t
  have hV : ContinuousAt V x :=
    ((continuousAt_id.sub continuousAt_const).smul hg.deriv.continuousAt).add
      (continuousAt_const.smul hg.continuousAt)
  have hc : ContinuousAt (fun t => (A t).mulVec (V t) s) x :=
    (continuous_apply s).continuousAt.comp
      ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hA.prodMk hV))
  have hu : (A x).mulVec (V x) s = 0 := by
    apply cancel_at_center (n := n-1) hc
    filter_upwards [he.eventuallyEq_nhds,hg.eventually_analyticAt,hd] with t ht ht' hd'
    have hh := ((((hasDerivAt_id' t).sub_const x).pow n).smul ht'.differentiableAt.hasDerivAt).congr_of_eventuallyEq ht
    have hh' : deriv f t = (t-x)^n • deriv g t + ((n:ℂ) * (t-x)^(n-1)) • g t := by
      simpa only [sub_add_cancel,mul_one] using (hh.add_const (f x)).deriv
    have he' : (t-x)^(n-1) • V t = deriv f t := by
      rw [show V t = _ + _ from rfl,smul_add,smul_smul,smul_smul,mul_comm _ (n:ℂ),← pow_succ,
        Nat.sub_add_cancel hn,hh']
    have hv := hd' s (by omega)
    rw [← he',mulVec_smul] at hv
    exact hv
  simpa [hx,V,hn.ne'] using hu

theorem weight_localMax (hB : Polarized w a Q B) (hf : AnalyticAt ℂ f x)
    (hA : ContinuousAt A x) (hx : A x = 1) (hp : OnLevel a L (f x))
    (hl : ∀ᶠ t in 𝓝 x, ∀ s, L ≤ level a s → f t s = f x s)
    (hd : ∀ᶠ t in 𝓝 x, ∀ s, level a s < L-1 → (A t).mulVec (deriv f t) s = 0) :
    IsLocalMax (fun t => value w Q L ((power k B).mulVec (f t))) x := by
  let F := fun t => f t - f x
  have ha : AnalyticAt ℂ F x := hf.sub analyticAt_const
  by_cases ho : analyticOrderAt F x = ⊤
  · filter_upwards [analyticOrderAt_eq_top.mp ho] with t ht
    have he : f t = f x := sub_eq_zero.mp ht
    simp [he]
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ho
  obtain ⟨g,hg,hg₀,he⟩ := ha.analyticOrderAt_eq_natCast.mp hn.symm
  have hn' : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hg₀
    simpa [F,hz] using he.self_of_nhds.symm
  have hv := value_pos hB (leading hn' hg he hA hx hl hd) hg₀
  rw [value_pred,neg_pos] at hv
  have hc : ContinuousAt (fun t => value w Q L ((power k B).mulVec (g t))) x :=
    (continuous_value w Q L).continuousAt.comp
      ((continuous_const.matrix_mulVec continuous_id).continuousAt.comp hg.continuousAt)
  filter_upwards [he,hl,hc.eventually (gt_mem_nhds hv)] with t ht hl' hv'
  change value w Q L ((power k B).mulVec (f t)) ≤ value w Q L ((power k B).mulVec (f x))
  have hh : ∀ s, level a s = L → F t s = 0 := fun s hs => sub_eq_zero.mpr (hl' s hs.ge)
  rw [show f t = f x + F t by simp [F],value_add hB hp hh,ht,mulVec_smul,value_smul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv'.le)

end ZilberPink.Coordinates.HodgeMinors
