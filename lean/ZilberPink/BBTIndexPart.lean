import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.Polynomial.Eval.Defs
import ZilberPink.BBTIndexTrace

/-!
# Taking the constant and principal part at one finite pole
-/

namespace ZilberPink.RiemannCover.LineProjection

open Polynomial Filter
open scoped Topology

variable {f : ℂ → ℂ} {c : ℂ}

theorem exists_part (h : MeromorphicAt f c) :
    ∃ (p : Polynomial ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g c ∧ g c = 0 ∧
      ∀ᶠ z in 𝓝[≠] c, f z = p.eval (z-c)⁻¹ + g z := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing f with
  | zero =>
    have hf : AnalyticAt ℂ f c := by simpa using hn
    exact ⟨C (f c),fun z => f z - f c,hf.sub analyticAt_const,sub_self _,.of_forall fun _ => by simp⟩
  | succ n ih =>
    have hh : AnalyticAt ℂ (fun z => (z-c)^n • ((z-c) * f z)) c := by
      simpa only [pow_succ,smul_eq_mul,mul_assoc] using hn
    obtain ⟨p,g,⟨u,hu⟩,hg,he⟩ := ih hh
    let k := dslope g c
    have hk : AnalyticAt ℂ k c := ⟨_,hu.has_fpower_series_dslope_fslope⟩
    refine ⟨X * p + C (k c),fun z => k z - k c,hk.sub analyticAt_const,sub_self _,?_⟩
    filter_upwards [he,eventually_mem_nhdsWithin] with z hz hn
    have hn' : z - c ≠ 0 := sub_ne_zero.mpr hn
    have he' : (z - c) * k z = g z := by simpa [k,hg] using sub_smul_dslope g c z
    rw [eval_add,eval_mul,eval_X,eval_C,add_assoc,add_sub_cancel]
    apply mul_left_cancel₀ hn'
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hn',one_mul,he']
    exact hz

end ZilberPink.RiemannCover.LineProjection
