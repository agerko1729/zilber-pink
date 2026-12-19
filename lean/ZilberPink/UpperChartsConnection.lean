import ZilberPink.UpperChartsLegendre
import ZilberPink.UpperChartsRegular
import ZilberPink.HorizontalConnection

/-!
# The Legendre connection after a regular change of parameter
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

variable {d n : ℕ} {w : Vec d → Vec n} {q : Vec d → ℂ} {f : ℂ → Vec 2}

theorem regular_system (hw : ContinuousAt w 0) (hq : RegularOverAlgebraics w q)
    (h₀ : q 0 ≠ 0) (h₁ : q 0 ≠ 1) (i j : Fin 2) :
    RegularOverAlgebraics w (fun t => system (q t) i j) := by
  have hc (a : ℤ) := RegularOverAlgebraics.integerConstant (g := w) a
  have h : RegularOverAlgebraics w (fun t => q t * (1-q t)) := by
    simpa [sub_eq_add_neg] using hq.mul ((hc 1).add hq.negative)
  have hd : q 0 * (1-q 0) ≠ 0 := mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm)
  fin_cases i <;> fin_cases j
  · simpa [system] using hc 0
  · have h' : RegularOverAlgebraics w (fun t => 4*(q t*(1-q t))) := by
      simpa using (hc 4).mul h
    exact h'.inv hw (mul_ne_zero (by norm_num) hd)
  · simpa [system] using hc 1
  · simpa [system,sub_eq_add_neg] using (((hc 2).mul hq).add (hc (-1))).mul (h.inv hw hd)

theorem derivative_legendreFrame {x : Vec d} (hq : DifferentiableAt ℂ q x)
    (hf : AnalyticAt ℂ f (q x)) (ho : LegendreODE f (q x)) (h₀ : q x ≠ 0) (h₁ : q x ≠ 1) (v : Vec d) :
    derivativeAt (legendreFrame f ∘ q) x v = legendreFrame f (q x) * (fderiv ℂ q x v • system (q x)) := by
  rw [mul_smul_comm]
  ext i j
  have hh := ((deriv_legendreFrame hf ho h₀ h₁ i j).comp_hasFDerivAt x hq.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun hh v).trans (mul_comm _ _)

theorem derivative_inverse_solution {r : ℕ} {S c : Vec d → Mat r} {x v : Vec d} {A : Mat r}
    (hS : ∀ i j, DifferentiableAt ℂ (fun t => S t i j) x)
    (hc : ∀ i j, DifferentiableAt ℂ (fun t => c t i j) x)
    (he : ∀ᶠ t in 𝓝 x, c t * S t = 1) (hd : derivativeAt S x v = S x * A) :
    derivativeAt c x v = -(A * c x) := by
  have hz : derivativeAt (fun _ : Vec d => (1 : Mat r)) x v = 0 := by
    ext i j
    change fderiv ℂ (fun _ : Vec d => (1 : Mat r) i j) x v = 0
    simp
  have hr : S x * c x = 1 := mul_eq_one_comm.mp he.self_of_nhds
  have hh := derivativeAt_congr (show (fun t => c t * S t) =ᶠ[𝓝 x] fun _ => 1 from he)
  rw [← hh,derivativeAt_mul hc hS,hd,← mul_assoc,he.self_of_nhds,one_mul] at hz
  have h := congrArg (fun U : Mat r => U * c x) hz
  change (A + derivativeAt c x v * S x) * c x = 0 * c x at h
  rw [add_mul,mul_assoc,hr,mul_one,zero_mul] at h
  exact eq_neg_of_add_eq_zero_right h

end UpperCharts

end
end ZilberPink.Coordinates
