import ZilberPink.LegendreMatch
import ZilberPink.LegendreGermPair
import ZilberPink.UpperChartsBetti
import ZilberPink.EulerDerivative

/-!
# Legendre systems along conjugate holomorphic germs
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet
open scoped Matrix.Norms.Frobenius

namespace PlaneGraph

def frame (x z : ℂ) : Mat 2 := legendreFrame (Patch.pick x).sol z

theorem mem_pick {x : ℂ} (h : x ∉ twice) : x ∈ (Patch.pick x).region := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact Patch.covers h.1 h.2

theorem det_frame {x : ℂ} (h : x ∉ twice) : (frame x x).det ≠ 0 := (Patch.pick x).independent (mem_pick h)

def along (T : Mat 2) (f : ℂ → ℂ) (t : ℂ) : Mat 2 := T * frame (f 0) (f t)

def coefficient (f : ℂ → ℂ) (t : ℂ) : Mat 2 := deriv f t • system (f t)

theorem analytic_along (T : Mat 2) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : f 0 ∉ twice) :
    AnalyticEntries (along T f) := by
  intro i j
  change AnalyticAt ℂ (fun t => ∑ k, T i k * frame (f 0) (f t) k j) 0
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.mul ((analytic_legendreFrame ((Patch.pick _).analytic_solution (mem_pick h)) k j).comp hf)

theorem equation_along (T : Mat 2) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : f 0 ∉ twice) (i j : Fin 2) :
    deriv (fun t => along T f t i j) =ᶠ[𝓝 0] fun t => (along T f t * coefficient f t) i j := by
  let k := Patch.pick (f 0)
  have hm := hf.continuousAt.tendsto.eventually (k.isOpen.mem_nhds (mem_pick h))
  have hn : f 0 ≠ 0 ∧ f 0 ≠ 1 := by simpa [twice] using h
  filter_upwards [hm,hf.eventually_analyticAt,hf.continuousAt.eventually_ne hn.1,
    hf.continuousAt.eventually_ne hn.2] with t ht ha h₀ h₁
  have H : HasDerivAt (frame (f 0)) (frame (f 0) (f t) * system (f t)) (f t) :=
    Fuchsian.hasDerivAt_mat (deriv_legendreFrame (k.analytic_solution ht) (k.ode_sol ht) h₀ h₁)
  have hd : HasDerivAt (along T f) (along T f t * coefficient f t) t := by
    apply ((H.scomp t ha.differentiableAt.hasDerivAt).const_mul T).congr_deriv
    simp only [along,coefficient,mul_smul_comm,mul_assoc]
  exact (Fuchsian.hasDerivAt_entry hd i j).deriv

variable {I : Type} {x y : ℂ → I → ℂ} {σ : ArithmeticAut} {f g : ℂ → ℂ}

theorem coefficient_pair (H : ConjugateODE σ.toRingEquiv x y)
    (h : RationalPair σ.toRingEquiv x y f g) (hf : f 0 ∉ twice) (hg : g 0 ∉ twice) :
    RationalEntries σ x y (coefficient f) (coefficient g) := by
  have hc (k : ℕ) : RationalPair σ.toRingEquiv x y (fun _ => (k : ℂ)) (fun _ => (k : ℂ)) := by
    simpa using RationalPair.const (σ := σ.toRingEquiv) (x := x) (y := y) (k:ℂ)
  have hu : RationalPair σ.toRingEquiv x y (fun t => f t*(1-f t)) (fun t => g t*(1-g t)) := by
    simpa only [Nat.cast_one,sub_eq_add_neg] using h.mul ((hc 1).add h.neg)
  have hn {w : ℂ} (hw : w ∉ twice) : w*(1-w) ≠ 0 := by
    simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    exact mul_ne_zero hw.1 (sub_ne_zero.mpr (Ne.symm hw.2))
  have hv : RationalEntries σ x y (system ∘ f) (system ∘ g) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [system] using hc 0
    · have hh : RationalPair σ.toRingEquiv x y (fun t => 4*(f t*(1-f t))) (fun t => 4*(g t*(1-g t))) := by
        simpa using (hc 4).mul hu
      exact hh.inv (mul_ne_zero (by norm_num) (hn hf)) (mul_ne_zero (by norm_num) (hn hg))
    · simpa [system] using hc 1
    · simpa [system,sub_eq_add_neg] using (((hc 2).mul h).add (hc 1).neg).mul (hu.inv (hn hf) (hn hg))
  exact fun i j => (h.derivative H).mul (hv i j)

end PlaneGraph
end
end ZilberPink.Legendre
