import ZilberPink.EulerPatch
import ZilberPink.HiggsScalarFiltered

/-!
# Arithmetic patches from filtered connections on a punctured line

Descent of the connection suffices when the nonzero graded
endomorphism fields vanish. The resulting patch uses the marking
of the center, even when the center is transcendental.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Filter
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {d n r : ℕ} {x : Space P} {V : Variation (model P) r}
    {A : ℂ → Mat r} {w : Vec d → Vec n} {f : Vec d → ℂ}

private theorem regular_power (hf : RegularOverAlgebraics w f) (k : ℕ) :
    RegularOverAlgebraics w (fun t => f t ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using regular_constant (w := w) isAlgebraic_one
  | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem regular_eval_line (hf : RegularOverAlgebraics w f)
    (p : Polynomial ℂ) (h : ∀ k, IsAlgebraic ℚ (p.coeff k)) :
    RegularOverAlgebraics w (fun t => p.eval (f t)) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact RegularOverAlgebraics.sum _ fun k => (regular_constant (h k)).mul (regular_power hf k)

private theorem regular_poles_line (hf : RegularOverAlgebraics w f)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) : RegularOverAlgebraics w (fun t => poles P (f t)) := by
  induction P using Finset.induction_on with
  | empty => simpa only [poles, Finset.prod_empty] using regular_constant (w := w) isAlgebraic_one
  | insert a P ha ih =>
    have hr := ih (fun z hz => hp z (Finset.mem_insert_of_mem hz))
    have h := hf.add (regular_constant (hp a (Finset.mem_insert_self ..)).neg)
    simpa only [poles, Finset.prod_insert ha, sub_eq_add_neg] using h.mul hr

theorem ArithmeticRegular.on_plot (h : ArithmeticRegular P A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (L : (model P).ImmersedPlot (whole (Space P)) x d)
    (i j : Fin r) : RegularOverAlgebraics ((model P).chart L.j ∘ L.g)
      (fun t => A (coord (L.g t)) i j) := by
  obtain ⟨N, q, hq, he⟩ := h
  have hN := regular_eval_line (regular_coord L) (q i j) (hq i j)
  have hD := regular_power (regular_poles_line (regular_coord L) hp) N
  have hn := pow_ne_zero N ((poles_ne_zero _ _).mpr (coord_notMem (L.g 0)))
  apply (hN.mul (hD.inv (L.plot.analytic_chart L.chart.self_of_nhds).continuousAt hn)).congr
  exact Eventually.of_forall fun t =>
    (div_eq_mul_inv _ _).symm.trans (he _ (coord_notMem (L.g t)) i j).symm

/-- The constant filtration in the descended frame is the standard flag. -/
def Realization.standardPatch (C : Realization V A) (h : ArithmeticRegular P A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (he : ∀ y p, C.filtration y p = step V.label 1 p)
    (L : (model P).ImmersedPlot (whole (Space P)) x d) : V.ArithmeticPatch L := by
  have hb (i j : Fin r) : IsAlgebraic ℚ ((1 : Mat r) i j) := by
    rw [Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  exact C.arithmeticPatch L 1 (by simp) hb he (h.on_plot hp L)

@[simp] theorem Realization.standardPatch_i (C : Realization V A) (h : ArithmeticRegular P A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (he : ∀ y p, C.filtration y p = step V.label 1 p)
    (L : (model P).ImmersedPlot (whole (Space P)) x d) : (C.standardPatch h hp he L).i = x := rfl

theorem ArithmeticConnection.exists_patch (h : ArithmeticConnection V)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hv : HiggsGerm.EndVanishing V)
    (L : (model P).ImmersedPlot (whole (Space P)) x d) :
    ∃ D : V.ArithmeticPatch L, D.i = x := by
  obtain ⟨B, C, hb, _, he⟩ := h.filtered hp hv
  exact ⟨C.standardPatch hb hp he L, rfl⟩

theorem ArithmeticConnection.exists_patch_of_full (h : ArithmeticConnection V)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {z : Space P} (hv : V.FullMonodromyLie (smooth P) z)
    (L : (model P).ImmersedPlot (whole (Space P)) x d) :
    ∃ D : V.ArithmeticPatch L, D.i = x :=
  h.exists_patch hp (HiggsGerm.endVanishing_of_full hv) L

end
end ZilberPink.Fuchsian
