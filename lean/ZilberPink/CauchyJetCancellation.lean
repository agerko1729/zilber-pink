import ZilberPink.FrameTaylorConvolution

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
variable {I : Type} [Fintype I] {d : ℕ}

theorem analytic_mulVec {A : ℂ → Matrix I I ℂ} {u : ℂ → I → ℂ} {s : ℂ}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) s) (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) s) (i : I) :
    AnalyticAt ℂ (fun t => (A t).mulVec (u t) i) s :=
  Finset.analyticAt_fun_sum _ fun j _ => (ha i j).mul (hu j)

omit [Fintype I] in
theorem poly_analytic (v : Modes I d → ℂ) (a z : ℂ) (i : I) :
    AnalyticAt ℂ (fun t => polynomial v (a+t) i) z :=
  Finset.analyticAt_fun_sum _ fun j _ => ((analyticAt_const.add analyticAt_id).pow j.val).mul analyticAt_const

omit [Fintype I] in
theorem polynomial_at (v : Modes I d → ℂ) (z : ℂ) (i : I) :
    AnalyticAt ℂ (fun t => polynomial v t i) z := by simpa using poly_analytic v 0 z i

omit [Fintype I] in
theorem read_congr {u v : ℂ → I → ℂ} (he : u =ᶠ[𝓝 0] v) : read d u = read d v := by
  funext j
  have ht : (fun t => u t j.2) =ᶠ[𝓝 0] fun t => v t j.2 := he.mono fun _ hz => congrFun hz _
  unfold FrameTaylor.read OrbitDescent.Jet.coeff
  rw [ht.iteratedDeriv_eq j.1]

omit [Fintype I] in
theorem read_sub {u v : ℂ → I → ℂ} (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) 0)
    (hv : ∀ i, AnalyticAt ℂ (fun t => v t i) 0) :
    read d (fun t => u t - v t) = read d u - read d v := by
  funext i
  unfold FrameTaylor.read OrbitDescent.Jet.coeff
  simp only [Pi.sub_apply,iteratedDeriv_fun_sub (hu _).contDiffAt (hv _).contDiffAt,sub_div]

/-- Within the truncated jet, entrywise analytic multiplication only
depends on the input jet. -/
theorem multiply_read {B : ℂ → Matrix I I ℂ} {u v : ℂ → I → ℂ}
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) 0) (hv : ∀ i, AnalyticAt ℂ (fun t => v t i) 0)
    (he : read d u = read d v) :
    read d (fun t => (B t).mulVec (u t)) = read d (fun t => (B t).mulVec (v t)) := by
  rw [← series_read B u hb hu,← series_read B v hb hv,he]

end
end ZilberPink.CauchyJet
