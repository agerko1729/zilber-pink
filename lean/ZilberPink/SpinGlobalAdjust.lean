import ZilberPink.SpinJetNeutral
import ZilberPink.DiskFlowConst

/-!
# Adjusting a local correction by a flat endomorphism

In a fundamental frame a constant discrepancy can be
absorbed by changing the local solution of the
inhomogeneous equation.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter Infinitesimal DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {x : ℂ} {A F : ℂ → Mat r}

theorem fundamental_near (hd : (F x).det ≠ 0) (hf : ∀ᶠ t in 𝓝 x, LinearAt A F t) :
    ∀ᶠ t in 𝓝 x, Fundamental A F t := by
  have h : ContinuousAt (fun t => (F t).det) x :=
    continuous_id.matrix_det.continuousAt.comp hf.self_of_nhds.continuousAt
  exact (h.eventually_ne hd).and hf

variable {δ : ArithmeticDerivation} {Q : Square 3 ℚ} {v : ℂ → Vec 3} {A F B C : ℂ → Mat 3}

theorem Neutral.congr (h : Neutral Q v B x) (he : B =ᶠ[𝓝 x] C) : Neutral Q v C x := by
  obtain ⟨U,hU,L,hL,h⟩ := h
  refine ⟨U ∩ {t | B t = C t},inter_mem hU he,L,hL,fun R hR hL' t ht s hs hts => ?_⟩
  obtain ⟨c,hc⟩ := h R hR hL' t ht.1 s hs.1 hts
  exact ⟨c,by rw [deltaAction,← ht.2,← hs.2]; exact hc⟩

theorem adjust_neutral {E : Mat 3} (h : Neutral Q v (fun t => discrepancy δ F B t - E) x)
    (hd : (F x).det ≠ 0) (hf : ∀ᶠ t in 𝓝 x, LinearAt A F t)
    (h₁ : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t) :
    ∃ B', Neutral Q v (discrepancy δ F B') x ∧ ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B' t := by
  let B' := fun t => B t + connect F F E t
  have hh := fundamental_near hd hf
  refine ⟨B',h.congr ?_,?_⟩
  · filter_upwards [hh] with t ht
    have hu := isUnit_iff_ne_zero.mpr ht.1
    simp only [discrepancy,B',connect,add_mul,mul_sub,mul_add,mul_assoc,
      (F t).nonsing_inv_mul hu,(F t).nonsing_inv_mul_cancel_left _ hu,mul_one]
    abel
  filter_upwards [hh,h₁] with t ht hk
  refine (hk.add (ht.connects ht E)).congr_deriv ?_
  simp only [B',mul_add,add_mul]
  abel

end
end ZilberPink.Fuchsian.SpinSquare
