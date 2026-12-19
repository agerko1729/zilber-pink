import ZilberPink.ArithmeticFrameInverse

namespace ZilberPink.ArithmeticFrame.Regular

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {f : M.Ω → ℂ}

theorem analytic_chart (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) :
    AnalyticAt ℂ (f ∘ (M.S.A.chart x).lift) (M.π x).val := by
  obtain ⟨p,q,hq,he⟩ := hf x
  let u := (M.S.A.chart x).lift
  have ha (p : MvPolynomial (Fin (n+1)) K) : AnalyticAt ℂ (fun t => ev M (u t) p) (M.π x).val :=
    (Good.polynomial (Good.coord h) p).controlled.analytic x
  have hn : ev M (u (M.π x).val) q ≠ 0 := by rw [show u (M.π x).val = x from (M.S.A.chart x).recover (M.S.A.mem x)];exact hq
  refine ((ha p).div (ha q) hn).congr ?_
  filter_upwards [(ha q).continuousAt.eventually_ne hn] with t ht
  exact (div_eq_iff ht).mpr (he _)

theorem action (hf : Regular M f) (h : M.IsArithmetic) (σ : ArithmeticAut) (x : M.Ω) :
    f ((h.conjugate σ).map x) = σ (f x) := by
  obtain ⟨p,q,hq,he⟩ := hf x
  let y := (h.conjugate σ).map x
  have ha (p : MvPolynomial (Fin (n+1)) K) : ev M y p = σ (ev M x p) :=
    (Good.polynomial (Good.coord h) p).action σ x
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr hq)
  change f y * σ (ev M x q) = _
  rw [← map_mul,← he x,← ha,← ha,he y]

end
end ZilberPink.ArithmeticFrame.Regular
