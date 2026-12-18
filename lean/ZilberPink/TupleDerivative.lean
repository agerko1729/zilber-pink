import ZilberPink.ImplicitDerivative
import ZilberPink.TupleChart

/-!
# Algebraic formulas for the derivative of a tuple chart

Every complex tuple admits a chart whose Jacobian entries are regular
functions over the algebraic numbers of the moving ambient tuple. In
the dependent-coordinate step, implicit differentiation introduces
only a denominator nonzero at the center.
-/

namespace ZilberPink.Specialization

open Coordinates Filter
open scoped Topology

variable {n d : ℕ} {x : Vec n} {z : ℂ}

/-- Directional derivatives along vectors with algebraic entries,
in particular all coordinate partial derivatives, are regular germs
over the algebraic numbers in the ambient tuple. -/
def Chart.Regular (c : Chart x d) : Prop :=
  ∀ v : Vec d, (∀ j, IsAlgebraic ℚ (v j)) → ∀ i,
    RegularOverAlgebraics c.g (fun t => fderiv ℂ c.g t v i)

theorem Chart.Regular.partial {c : Chart x d} (hc : c.Regular) (j : Fin d) (i : Fin n) :
    RegularOverAlgebraics c.g (fun t => fderiv ℂ c.g t (Pi.single j 1) i) := by
  refine hc _ ?_ i
  intro k
  simp only [Pi.single_apply]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

private noncomputable def tailMap (d : ℕ) : Vec (d + 1) →L[ℂ] Vec d :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)

private theorem regular_tail {c : Chart x d} (hc : c.Regular) (v : Vec (d + 1))
    (hv : ∀ j, IsAlgebraic ℚ (v j)) (i : Fin n) :
    RegularOverAlgebraics (c.g ∘ tailMap d) (fun t => fderiv ℂ (c.g ∘ tailMap d) t v i) := by
  obtain ⟨p, q, hp⟩ := hc (Fin.tail v) (fun j => hv j.succ) i
  have ht : Tendsto (tailMap d) (𝓝 0) (𝓝 0) := (tailMap d).continuous.continuousAt
  refine ⟨p, q, ?_⟩
  filter_upwards [ht.eventually hp, ht.eventually c.analytic.eventually_analyticAt] with t h ha
  rw [fderiv_comp t ha.differentiableAt (tailMap d).differentiableAt, (tailMap d).fderiv]
  exact h

private theorem regular_first {h : Vec (d + 1) → Vec n} (v : Vec (d + 1))
    (hv : IsAlgebraic ℚ (v 0)) (z : ℂ) :
    RegularOverAlgebraics h (fun t => fderiv ℂ (fun u : Vec (d + 1) => z + u 0) t v) := by
  let b : algebraicClosure ℚ ℂ := ⟨v 0, mem_algebraicClosure_iff.mpr hv⟩
  refine (RegularOverAlgebraics.polynomial (z := h) (MvPolynomial.C b)).congr ?_
  refine Eventually.of_forall fun t => ?_
  simp only [MvPolynomial.eval₂_C, fderiv_const_add]
  let P : Vec (d + 1) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  change P v = fderiv ℂ P t v
  rw [P.fderiv]

private theorem regular_cons {h : Vec d → Vec n} {a : Vec d → ℂ} {v : Vec d}
    (hh : AnalyticAt ℂ h 0)
    (hc : AnalyticAt ℂ (fun t => (Fin.cons (a t) (h t) : Vec (n + 1))) 0)
    (hr : RegularOverAlgebraics (fun t => (Fin.cons (a t) (h t) : Vec (n + 1)))
      (fun t => fderiv ℂ a t v))
    (ht : ∀ i, RegularOverAlgebraics h (fun t => fderiv ℂ h t v i)) :
    ∀ i, RegularOverAlgebraics (fun t => (Fin.cons (a t) (h t) : Vec (n + 1)))
      (fun t => fderiv ℂ (fun u => (Fin.cons (a u) (h u) : Vec (n + 1))) t v i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply hr.congr
    filter_upwards [hc.eventually_analyticAt] with t ha
    exact congrArg (fun L : Vec d →L[ℂ] ℂ => L v) (fderiv_apply ha.differentiableAt 0)
  · apply ((ht j).cons a).congr
    filter_upwards [hc.eventually_analyticAt, hh.eventually_analyticAt] with t ha hb
    exact congrArg (fun L : Vec d →L[ℂ] ℂ => L v)
      ((fderiv_apply hb.differentiableAt j).symm.trans (fderiv_apply ha.differentiableAt j.succ))

theorem Chart.Regular.free {c : Chart x d} (hc : c.Regular) (hf : Free z x) :
    (c.free hf).Regular := by
  intro v hv
  let a := fun t : Vec (d + 1) => z + t 0
  exact regular_cons (a := a) (h := c.g ∘ tailMap d)
    (c.analytic.comp_of_eq (analyticAt_tail 0) rfl) (c.free hf).analytic
    (regular_first v (hv 0) z) (regular_tail hc v hv)

theorem Chart.Regular.graph {c : Chart x d} (hc : c.Regular)
    {f : Vec n → ℂ} (ha : AnalyticAt ℂ f x) (h₀ : f x = z) (hf : OnGraph z x f)
    {p : Polynomial (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ))}
    (hp : p.eval₂ (value x) z = 0) (hd : p.derivative.eval₂ (value x) z ≠ 0) :
    (c.graph ha h₀ hf).Regular := by
  intro v hv
  let G := fun t => f (c.g t)
  have hG : AnalyticAt ℂ G 0 := ha.comp_of_eq c.analytic c.center
  have he : ∀ᶠ t in 𝓝 (0 : Vec d), p.eval₂ (value (c.g t)) (G t) = 0 :=
    (c.graph ha h₀ hf).lands.mono fun t ht => Specializes.transfer ht p hp
  have hd' : p.derivative.eval₂ (value (c.g 0)) (G 0) ≠ 0 := by
    simpa only [G, c.center, h₀] using hd
  exact regular_cons (a := G) c.analytic (c.graph ha h₀ hf).analytic
    (regular_implicit_derivative (v := fun _ => v) p hG c.analytic he hd' (hc v hv)) (hc v hv)

/-- Existence of local coordinates and algebraically regular
Jacobian entries without assumptions on the tuple. -/
theorem exists_regular_chart (x : Vec n) : ∃ (d : ℕ) (c : Chart x d), c.Regular := by
  induction n with
  | zero => exact ⟨0, Chart.empty x, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨d, c, hc⟩ := ih (Fin.tail x)
    rw [← Fin.cons_self_tail x]
    rcases free_or_graph (x 0) (Fin.tail x) with h | ⟨f, ha, h₀, hf, p, hp, hd⟩
    · exact ⟨d + 1, c.free h, hc.free h⟩
    · exact ⟨d, c.graph ha h₀ hf, hc.graph ha h₀ hf hp hd⟩

end ZilberPink.Specialization
