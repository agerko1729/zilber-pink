import ZilberPink.LegendreDeltaBranch
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The nome has a zero of positive order at the first puncture

The unit translation between cuts changes the sign of the
nome. The adjusted function on the left patch is bounded.
The involution exchanging the two cuts fixes zero and changes
the sign of the extension there.
-/

namespace ZilberPink.Legendre.Delta

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

private def parameter (z : ℂ) : ℂ := by
  classical
  exact if z ∈ cut then nome (tau z) else -nome (tau (T z))

private theorem parameter_cut (hz : z ∈ cut) : parameter z = nome (tau z) := by
  simp [parameter,hz]

private theorem parameter_left (hz : z ∈ Patch.left.region) : parameter z = -nome (tau (T z)) := by
  by_cases h : z ∈ cut
  · rw [parameter_cut h,nome_tau_T (Patch.overlap (i := .middle) h hz (by decide)),neg_neg]
  simp [parameter,h]

private theorem analytic_parameter (hz : z ∈ cut ∨ z ∈ Patch.left.region) :
    AnalyticAt ℂ parameter z ∧ ‖parameter z‖ ≤ 1 := by
  rcases hz with hz | hz
  · refine ⟨((analytic_nome _).comp (analytic_tau hz)).congr ?_,?_⟩
    · exact (open_cut.eventually_mem hz).mono fun _ h => (parameter_cut h).symm
    rw [parameter_cut hz]
    exact (norm_nome_lt_one (tau_upper hz.1 hz.2)).le
  refine ⟨((analytic_nome _).comp (Patch.left.analytic_value hz)).neg.congr ?_,?_⟩
  · exact (Patch.left.isOpen.eventually_mem hz).mono fun _ h => (parameter_left h).symm
  rw [parameter_left hz,norm_neg]
  exact (norm_nome_lt_one (Patch.left.positive_value hz)).le

private theorem exists_parameter :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ ∀ z ∈ cut, f z = nome (tau z) := by
  let U : Set ℂ := {x | x.re < 1}
  have hu : U ∈ 𝓝 (0:ℂ) := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  have h (x : ℂ) (hx : x ∈ U \ {0}) : AnalyticAt ℂ parameter x ∧ ‖parameter x‖ ≤ 1 := by
    apply analytic_parameter
    by_cases hn : x.im = 0
    swap
    · exact .inl (cut_nonreal hn)
    rcases lt_trichotomy x.re 0 with hl | he | hr
    · exact .inr (.inl hl)
    · exact (hx.2 (Complex.ext he hn)).elim
    exact .inl (mem_cut.mpr (.inl ⟨hr,hx.1⟩))
  have ha : DifferentiableOn ℂ parameter (U \ {0}) := fun x hx => (h x hx).1.differentiableAt.differentiableWithinAt
  have hb : BddAbove ((norm ∘ parameter) '' (U \ {0})) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).2
  let f := update parameter 0 (limUnder (𝓝[≠] 0) parameter)
  have hf : AnalyticAt ℂ f 0 := (Complex.differentiableOn_update_limUnder_of_bddAbove hu ha hb).analyticAt hu
  have he (x : ℂ) (hx : x ∈ cut) : f x = nome (tau x) := by
    simp only [f,update_of_ne (cut_ne_zero hx),parameter_cut hx]
  refine ⟨f,hf,?_,he⟩
  have h₀ : T 0 = 0 := by simp [T]
  have hh : (f ∘ T) 0 = -f 0 := by
    apply eq_of_nonreal (hf.comp_of_eq (analytic_T zero_ne_one) h₀).continuousAt hf.neg.continuousAt
    exact .of_forall fun x hx => by
      change f (T x) = -f x
      rw [he _ (cut_nonreal (T_im_ne hx)),he _ (cut_nonreal hx),nome_tau_T hx]
  rw [comp_apply,h₀] at hh
  linear_combination hh/2

theorem order_nome :
    ∃ (m : ℕ) (a : ℂ → ℂ), 0 < m ∧ AnalyticAt ℂ a 0 ∧ a 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, z ∈ cut → nome (tau z) = z^m * a z := by
  obtain ⟨f,hf,h₀,he⟩ := exists_parameter
  have hn : ¬ ∀ᶠ z in 𝓝 0, f z = 0 := by
    intro hn
    obtain ⟨z,hz,ht⟩ := ((frequently_nonreal 0).and_eventually hn).exists
    exact nome_ne _ ((he z (cut_nonreal hz)).symm.trans ht)
  obtain ⟨m,a,ha,ha₀,h⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hh
    have hp := h.self_of_nhds
    rw [h₀,hh,pow_zero,one_smul] at hp
    exact ha₀ hp.symm
  refine ⟨m,a,hm,ha,ha₀,h.mono fun z hz ht => ?_⟩
  simpa only [he z ht,sub_zero,smul_eq_mul] using hz

end
end ZilberPink.Legendre.Delta
