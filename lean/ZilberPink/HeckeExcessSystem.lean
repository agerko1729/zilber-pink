import ZilberPink.HeckeExcessJets
import ZilberPink.LegendreDeltaInvariant

/-!
# Polynomial initial equations for simultaneous Legendre period graphs
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter Coordinates UpperCharts PlaneGraph
open scoped Topology
noncomputable section

abbrev Family (k : ℕ) := Fin k → MatchCurve
abbrev Index (k : ℕ) := Fin k × MatchCurve.Index
variable {k : ℕ}

def state (G : Family k) (t : ℂ) (i : Index k) : ℂ := (G i.1).state t i.2
def values (G : Family k) (t : ℂ) (i : Fin k) : ℂ := jInvariant ((G i).y t)

theorem analytic_state (G : Family k) (i : Index k) : AnalyticAt ℂ (fun t => state G t i) 0 :=
  (G i.1).analytic_state i.2

local notation "Term" => Expr (state (k:=k))

private theorem regular_den {w : ℂ} (h : w ∉ twice) : w ≠ 0 ∧ 1-w ≠ 0 := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact ⟨h.1,sub_ne_zero.mpr (Ne.symm h.2)⟩

private theorem system_term {f : Family k → ℂ → ℂ} (h : Term f) (hf : ∀ G, f G 0 ∉ twice)
    (i j : Fin 2) : Term (fun G t => system (f G t) i j) := by
  have hc := Expr.scalar (v:=state (k:=k))
  have hu := h.mul ((hc 1).sub h)
  have hn (G) := mul_ne_zero (regular_den (hf G)).1 (regular_den (hf G)).2
  fin_cases i <;> fin_cases j
  · simpa [system] using hc 0
  · exact ((hc 4).mul hu).inv (fun G => mul_ne_zero (by norm_num) (hn G))
  · simpa [system] using hc 1
  · simpa [system] using (((hc 2).mul h).sub (hc 1)).mul (hu.inv hn)

private theorem block_term {f : Family k → ℂ → ℂ} (T : Family k → Mat 2)
    (ha : ∀ G, AnalyticAt ℂ (f G) 0) (hf : ∀ G, f G 0 ∉ twice)
    (h : Term f) (hd : Term (fun G => deriv (f G)))
    (hv : ∀ i j, Term (fun G t => along (T G) (f G) t i j)) (i j : Fin 2) :
    Term (fun G => deriv (fun t => along (T G) (f G) t i j)) := by
  have he (l : Fin 2) := (hv i l).mul (hd.mul (system_term h hf l j))
  have hm : Term (fun G t => (along (T G) (f G) t * coefficient (f G) t) i j) := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact (he 0).add (he 1)
  exact hm.congr fun G => (equation_along _ (ha G) (hf G) i j).symm

theorem system_diff (i : Index k) : Term (fun G => deriv (fun t => state G t i)) := by
  obtain ⟨l,i⟩ := i
  have hz : Term (fun G => (G l).z) := Expr.coord (v:=state (k:=k)) (l,.inl 0)
  have hy : Term (fun G => (G l).y) := Expr.coord (v:=state (k:=k)) (l,.inl 1)
  have ha (i j : Fin 2) : Term (fun G t => (G l).A t i j) := Expr.coord (v:=state (k:=k)) (l,.inr (.inl (i,j)))
  have hb (i j : Fin 2) : Term (fun G t => (G l).B t i j) := Expr.coord (v:=state (k:=k)) (l,.inr (.inr (i,j)))
  have hd : Term (fun G => deriv (G l).z) :=
    (Expr.scalar 1).congr fun G => .of_forall fun t => ((G l).deriv_z t).symm
  have h₁ : Term (fun G t => vertical ((G l).A t) ((G l).B t)) :=
    ((ha 0 0).mul (hb 1 1)).sub ((ha 1 0).mul (hb 0 1))
  have h₂ : Term (fun G t => vertical ((G l).B t) ((G l).A t)) :=
    ((hb 0 0).mul (ha 1 1)).sub ((hb 1 0).mul (ha 0 1))
  have he : Term (fun G => deriv (G l).y) := by
    apply (h₂.mul (h₁.inv fun G => (G l).regular)).congr
    intro G
    simpa only [div_eq_mul_inv] using (G l).speed.symm
  rcases i with i|i|i
  · fin_cases i
    · exact hd
    · exact he
  · exact block_term (fun G => (G l).T) (fun G => (G l).analytic_z) (fun G => (G l).hz) hz hd ha i.1 i.2
  · exact block_term (fun G => (G l).U) (fun G => (G l).analytic) (fun G => (G l).hy) hy he hb i.1 i.2

theorem value_term (i : Fin k) : Term (fun G t => values G t i) := by
  have h : Term (fun G => (G i).y) := Expr.coord (v:=state (k:=k)) (i,.inl 1)
  have hx := (Expr.scalar 1).sub h
  have hd := ((h.pow 2).mul (hx.pow 2)).inv (fun G =>
    mul_ne_zero (pow_ne_zero _ (regular_den (G i).hy).1) (pow_ne_zero _ (regular_den (G i).hy).2))
  simpa only [values,jInvariant,div_eq_mul_inv] using ((Expr.scalar 256).mul ((hx.add (h.pow 2)).pow 3)).mul hd

def Vanishes (p : MvPolynomial (Fin k) ℂ) (G : Family k) : Prop :=
  ∀ᶠ t in 𝓝 0, MvPolynomial.eval (values G t) p = 0

theorem polynomial_tests (p : MvPolynomial (Fin k) ℂ) :
    ∃ q : ℕ → MvPolynomial (Index k) ℂ, ∀ G, Vanishes p G ↔ ∀ n, MvPolynomial.eval (state G 0) (q n) = 0 :=
  (Expr.polynomial value_term p).tests analytic_state system_diff

end
end ZilberPink.Legendre.HeckeExcess
