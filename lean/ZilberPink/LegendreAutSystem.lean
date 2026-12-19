import ZilberPink.LegendreAutVelocity

/-!
# The rational vector field for a projective period correspondence
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet
namespace PlaneGraph.MatchCurve

abbrev Index := Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))

def state (C : MatchCurve) (t : ℂ) : Index → ℂ
  | .inl i => ![C.z t,C.y t] i
  | .inr (.inl s) => C.A t s.1 s.2
  | .inr (.inr s) => C.B t s.1 s.2

theorem analytic_state (C : MatchCurve) (i : Index) : AnalyticAt ℂ (fun t => C.state t i) 0 := by
  rcases i with (i|i|i)
  · fin_cases i
    · exact C.analytic_z
    · exact C.analytic
  · exact C.analytic_A _ _
  · exact C.analytic_B _ _

variable {σ : ℂ ≃+* ℂ} {C D : MatchCurve}
local notation "Pair" => RationalPair σ C.state D.state

private theorem nat_pair (k : ℕ) : Pair (fun _ => (k : ℂ)) (fun _ => (k : ℂ)) := by
  simpa using RationalPair.const (σ := σ) (x := C.state) (y := D.state) (k:ℂ)

private theorem system_pair {f g : ℂ → ℂ} (h : Pair f g) (hf : f 0 ∉ twice) (hg : g 0 ∉ twice)
    (i j : Fin 2) : Pair (fun t => system (f t) i j) (fun t => system (g t) i j) := by
  have hc := nat_pair (σ := σ) (C := C) (D := D)
  have hu : Pair (fun t => f t*(1-f t)) (fun t => g t*(1-g t)) := by
    simpa only [Nat.cast_one,sub_eq_add_neg] using h.mul ((hc 1).add h.neg)
  have hn {w : ℂ} (hw : w ∉ twice) : w*(1-w) ≠ 0 := by
    simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    exact mul_ne_zero hw.1 (sub_ne_zero.mpr (Ne.symm hw.2))
  fin_cases i <;> fin_cases j
  · simpa [system] using hc 0
  · have hh : Pair (fun t => 4*(f t*(1-f t))) (fun t => 4*(g t*(1-g t))) := by
      simpa using (hc 4).mul hu
    exact hh.inv (mul_ne_zero (by norm_num) (hn hf)) (mul_ne_zero (by norm_num) (hn hg))
  · simpa [system] using hc 1
  · simpa [system,sub_eq_add_neg] using (((hc 2).mul h).add (hc 1).neg).mul (hu.inv (hn hf) (hn hg))

private theorem block_pair {f g : ℂ → ℂ} (T U : Mat 2) (ha : AnalyticAt ℂ f 0) (hb : AnalyticAt ℂ g 0)
    (hf : f 0 ∉ twice) (hg : g 0 ∉ twice) (h : Pair f g) (hd : Pair (deriv f) (deriv g))
    (hv : ∀ i j, Pair (fun t => along T f t i j) (fun t => along U g t i j)) (i j : Fin 2) :
    Pair (deriv (fun t => along T f t i j)) (deriv (fun t => along U g t i j)) := by
  have hm : Pair (fun t => (along T f t * coefficient f t) i j)
      (fun t => (along U g t * coefficient g t) i j) := by
    simp only [Matrix.mul_apply]
    apply RationalPair.sum
    intro k _
    exact (hv i k).mul (hd.mul (system_pair h hf hg k j))
  exact hm.congr (equation_along T ha hf i j).symm (equation_along U hb hg i j).symm

theorem ode (h₀ : ∀ i, σ (C.state 0 i) = D.state 0 i) : ConjugateODE σ C.state D.state := by
  have hz : Pair C.z D.z := RationalPair.coord (I := Index) (.inl 0)
  have hy : Pair C.y D.y := RationalPair.coord (I := Index) (.inl 1)
  have ha (i j : Fin 2) : Pair (fun t => C.A t i j) (fun t => D.A t i j) :=
    RationalPair.coord (I := Index) (.inr (.inl (i,j)))
  have hb (i j : Fin 2) : Pair (fun t => C.B t i j) (fun t => D.B t i j) :=
    RationalPair.coord (I := Index) (.inr (.inr (i,j)))
  have hd : Pair (deriv C.z) (deriv D.z) := by
    refine (nat_pair 1).congr (.of_forall fun t => ?_) (.of_forall fun t => ?_) <;> simp [deriv_z]
  have h₁ : Pair (fun t => vertical (C.A t) (C.B t)) (fun t => vertical (D.A t) (D.B t)) := by
    simpa only [vertical,sub_eq_add_neg] using ((ha 0 0).mul (hb 1 1)).add ((ha 1 0).mul (hb 0 1)).neg
  have h₂ : Pair (fun t => vertical (C.B t) (C.A t)) (fun t => vertical (D.B t) (D.A t)) := by
    simpa only [vertical,sub_eq_add_neg] using ((hb 0 0).mul (ha 1 1)).add ((hb 1 0).mul (ha 0 1)).neg
  have he : Pair (deriv C.y) (deriv D.y) := by
    apply (h₂.mul (h₁.inv C.regular D.regular)).congr <;> simpa only [div_eq_mul_inv] using speed _ |>.symm
  refine ⟨C.analytic_state,D.analytic_state,h₀,?_⟩
  rintro (i|i|i)
  · fin_cases i
    · exact hd
    · exact he
  · exact block_pair C.T D.T C.analytic_z D.analytic_z C.hz D.hz hz hd ha i.1 i.2
  · exact block_pair C.U D.U C.analytic D.analytic C.hy D.hy hy he hb i.1 i.2

end PlaneGraph.MatchCurve
end
end ZilberPink.Legendre
