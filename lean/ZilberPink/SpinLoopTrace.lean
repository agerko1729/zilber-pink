import ZilberPink.SpinLoopRelated

/-! A varying conic line detects the return up to a sixth root of unity. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {U : Mat 3} {V : Mat 2}

theorem scalar_return {j : Fin 3} {G : ℂ → Mat 3} {H : ℂ → Mat 2} {t : ℂ}
    (ha : AnalyticAt ℂ (fun s => tau (H s)) t) (hd : deriv (fun s => tau (H s)) t ≠ 0)
    (h : ∀ᶠ s in 𝓝 t, Related j (G s) (H s) ∧ Related j (G s*U) (H s*V) ∧
      ((H s)⁻¹) 1 0 ≠ 0 ∧ (G s).det ≠ 0) (hu : U.det^2 = 1) (hv : V.det^2 = 1) :
    ∃ c : ℂ, c^6 = 1 ∧ U = c • sym V := by
  have hn : V.det ≠ 0 := by intro h; simp [h] at hv
  let c := (U * sym V⁻¹) 2 2
  have hc : U * sym V⁻¹ = c • (1 : Mat 3) :=
    scalar_of_axis ha hd (h.mono fun _ h => h.1.axis_preserved h.2.1 h.2.2.1 h.2.2.2)
  have he : U = c • sym V := by
    have h := congrArg (fun T => T * sym V) hc
    simpa only [mul_assoc,←sym_mul,nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hn),sym_one,mul_one,
      smul_mul_assoc,one_mul] using h
  refine ⟨c,?_,he⟩
  rw [he,det_smul,Fintype.card_fin,sym_det] at hu
  rw [show (c^3 * V.det^3)^2 = c^6 * (V.det^2)^3 by ring,hv,one_pow,mul_one] at hu
  exact hu

theorem algebraic_trace {c : ℂ} (hc : c^6 = 1) (he : U = c • sym V) (hv : V.det^2 = 1)
    (ht : IsAlgebraic ℚ V.trace) : IsAlgebraic ℚ U.trace := by
  have h : (sym V).trace = V.trace^2 - V.det := by
    simp [sym,Matrix.trace,Fin.sum_univ_two,Fin.sum_univ_three,det_fin_two];ring
  have ha : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n:=6) (by decide) (hc.symm ▸ isAlgebraic_one)
  have hd : IsAlgebraic ℚ V.det := IsAlgebraic.of_pow (n:=2) (by decide) (hv.symm ▸ isAlgebraic_one)
  rw [he,trace_smul,h]
  exact ha.mul ((ht.pow 2).sub hd)

end
end ZilberPink.Fuchsian.SpinSquare
