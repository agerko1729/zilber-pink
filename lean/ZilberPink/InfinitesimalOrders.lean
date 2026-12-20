import ZilberPink.InfinitesimalExtension

/-!
# A pole estimate for the infinitesimal gauge equation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

def SolvesAt (A B F : ℂ → Mat r) (t : ℂ) :=
  HasDerivAt F (A t * F t - F t * A t + B t) t

def PoleLE (p : ℂ) (e : ℕ) (B : ℂ → Mat r) :=
  ∃ C, AnalyticAt ℂ C p ∧ C =ᶠ[𝓝[≠] p] weight p e B

/-- The forcing term may have one more pole order than the solution.
No growth assumption on the single-valued solution is made. -/
theorem pole_bound (ha : NormalAt A p) (hb : PoleLE p (e+1) B)
    (h : ∀ᶠ t in 𝓝[≠] p, SolvesAt A B F t) : PoleLE p e F := by
  obtain ⟨U,hu,hs,he⟩ := ha
  obtain ⟨C,hc,hk⟩ := hb
  have hi : LocalEquation p 0 U (weight p 1 B) F := by
    filter_upwards [h,he] with t ht he
    unfold SolvesAt at ht
    refine ⟨ht.differentiableAt,?_⟩
    rw [show deriv F t = A t * F t - F t * A t + B t from ht.deriv,← he]
    simp only [weight,pow_one,Nat.cast_zero,zero_smul,zero_add,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm]
  have hj : LocalEquation p e U C (weight p e F) := by
    filter_upwards [hi.weighted e,hk] with t ht hk
    rw [hk]
    simpa only [weight,add_zero,smul_smul,← pow_add] using ht
  exact hj.removable hu hs hc

open DiskFlow
variable {G : ℂ → Mat r} {t : ℂ}

theorem SolvesAt.transport (h : SolvesAt A B F t) (hg : Between A C G t) (hn : (G t).det ≠ 0) :
    SolvesAt C (fun z => G z * B z * (G z)⁻¹) (fun z => G z * F z * (G z)⁻¹) t := by
  have hu := isUnit_iff_ne_zero.mpr hn
  unfold SolvesAt at h ⊢
  apply ((hg.fun_mul h).fun_mul (inverse_derivative hg hn)).congr_deriv
  simp only [mul_sub,sub_mul,add_mul,mul_add,neg_mul,mul_neg,mul_assoc,(G t).mul_nonsing_inv hu,
    (G t).nonsing_inv_mul_cancel_left _ hu,mul_one]
  abel

theorem SolvesAt.infinity (h : SolvesAt A B F t⁻¹) (ht : t ≠ 0) :
    SolvesAt (atInfinity A) (atInfinity B) (fun z => F z⁻¹) t := by
  unfold SolvesAt at h ⊢
  simpa only [Function.comp_def,atInfinity,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm] using
    h.scomp t (hasDerivAt_inv ht)

end Infinitesimal
end
end ZilberPink.Fuchsian
