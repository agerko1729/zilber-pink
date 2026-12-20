import ZilberPink.OUConnection
import ZilberPink.DiskGaugeChart
import ZilberPink.LogDegreeGauge

/-! Rational expressions in the parameter and normalized horizontal coordinates. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates DiskFlow OrbitDescent.Jet Filter Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x : ℂ} {A B : FilteredLine.Data r}

structure Flow (A : FilteredLine.Data r) (x : ℂ) where
  U : ℂ → Mat r
  initial : U x = 1
  equation : ∀ᶠ t in 𝓝 x, Fundamental (A none) U t

theorem exists_flow (h : RationalInParameter P A) (hx : x ∉ P) : Nonempty (Flow A x) := by
  obtain ⟨U,hu,hU⟩ := exists_fundamental (h.analytic none hx)
  exact ⟨U,hu,hU⟩

theorem translate (x : ℂ) : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by
  simpa only [add_zero] using (show ContinuousAt (fun t : ℂ => x+t) 0 from continuousAt_const.add continuousAt_id).tendsto

theorem untranslate {p : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, p (x+t)) : ∀ᶠ t in 𝓝 x, p t := by
  have hh : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show ContinuousAt (fun t : ℂ => t-x) x from continuousAt_id.sub continuousAt_const).tendsto
  filter_upwards [hh.eventually h] with t ht
  rwa [add_sub_cancel] at ht

namespace Flow

variable (F : Flow A x) (G : Flow B x)

def direct (t : ℂ) := F.U (x+t)
def reverse (t : ℂ) := (F.direct t)⁻¹

@[simp] theorem direct_zero : F.direct 0 = 1 := by simp [direct,F.initial]
@[simp] theorem reverse_zero : F.reverse 0 = 1 := by simp [reverse]

theorem analytic : AnalyticAt ℂ F.direct 0 := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp F.equation
  have hd : DifferentiableOn ℂ F.U (Metric.ball x s) := fun _ ht => (h ht).2.differentiableAt.differentiableWithinAt
  exact (hd.analyticAt (Metric.ball_mem_nhds x hs)).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)

theorem analytic_reverse : AnalyticAt ℂ F.reverse 0 := LogDegree.analytic_inverse F.analytic (by simp)

abbrev State (r : ℕ) := Option (Bool × Fin r × Fin r)

def state (t : ℂ) : State r → ℂ
  | none => x+t
  | some (true,i,j) => F.direct t i j
  | some (false,i,j) => F.reverse t i j

def Pair (σ : ArithmeticAut) (f g : ℂ → ℂ) := RationalPair σ.toRingEquiv F.state G.state f g

theorem poly (σ : ArithmeticAut) (p : Polynomial ℂ) :
    F.Pair G σ (fun t => p.eval (x+t)) (fun t => σ (p.eval (σ.symm (x+t)))) := by
  have hv : F.Pair G σ (fun t => x+t) (fun t => x+t) := RationalPair.coord none
  have hp (k : ℕ) : F.Pair G σ (fun t => (x+t)^k) (fun t => (x+t)^k) := by
    induction k with
    | zero => simpa only [pow_zero,Pair,map_one] using
        RationalPair.const (σ := σ.toRingEquiv) (x := F.state) (y := G.state) 1
    | succ k ih => simpa only [pow_succ,Pair] using RationalPair.mul ih hv
  simp_rw [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow,σ.apply_symm_apply]
  exact RationalPair.sum _ _ _ fun i _ => (RationalPair.const _).mul (hp i)

theorem coefficient (ha : RationalInParameter P A) (hz : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (σ : ArithmeticAut) (k i j) :
    F.Pair G σ (fun t => A k (x+t) i j) (fun t => act A σ k (x+t) i j) := by
  obtain ⟨m,q,hq⟩ := ha k
  let p := (polePolynomial P)^m
  have hp (t) : p.eval t = poles P t ^ m := by simp only [p,Polynomial.eval_pow,eval_polePolynomial]
  have hn (t) (ht : t ∉ P) : p.eval t ≠ 0 := by rw [hp]; exact pow_ne_zero _ ((poles_ne_zero _ _).mpr ht)
  have hi := RationalPair.inv (F.poly G σ p) (by simpa only [add_zero] using hn x hx)
    (by simpa only [add_zero,map_ne_zero] using hn _ (off_arithmetic hz σ.symm hx))
  have ho := (translate x).eventually (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx)
  apply (RationalPair.mul (F.poly G σ (q i j)) hi).congr
  · filter_upwards [ho] with t ht
    rw [hq _ ht,hp,div_eq_mul_inv]
  filter_upwards [ho] with t ht
  change _ = σ (A k (σ.symm (x+t)) i j)
  rw [hq _ (off_arithmetic hz σ.symm ht),hp,map_div₀,div_eq_mul_inv]

end Flow
end
end ZilberPink.Fuchsian.FilteredLine.LineJet
