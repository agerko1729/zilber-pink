import ZilberPink.TupleDerivative

/-!
# Derivatives of regular functions on a relation chart

Along a holomorphic tuple, a direction field that differentiates the
coordinates regularly also differentiates every regular function of
those coordinates regularly. Differentiate the identity obtained by
clearing the denominator, which is nonzero near the center.
-/

namespace ZilberPink

open Filter Coordinates Specialization
open scoped Topology

namespace Coordinates.RegularOverAlgebraics

open MvPolynomial

local notation "K" => algebraicClosure ℚ ℂ

variable {n d : ℕ} {g : Vec d → Vec n} {f : Vec d → ℂ} {v : Vec d → Vec d}

/-- A regular germ in a holomorphic tuple is holomorphic. -/
theorem analyticAt (hf : RegularOverAlgebraics g f) (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ f 0 := by
  obtain ⟨p, q, h⟩ := hf
  have ha (a : MvPolynomial (Fin n) K) : AnalyticAt ℂ (fun t => value (g t) a) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hg) a
  exact ((ha p).div (ha q) h.self_of_nhds.1).congr (h.mono fun _ ht => ht.2.symm)

theorem directional (hf : RegularOverAlgebraics g f) (hg : AnalyticAt ℂ g 0)
    (hv : ∀ i, RegularOverAlgebraics g (fun t => fderiv ℂ g t (v t) i)) :
    RegularOverAlgebraics g (fun t => fderiv ℂ f t (v t)) := by
  let P := fun (p : MvPolynomial (Fin n) K) t => value (g t) p
  let D := fun (p : MvPolynomial (Fin n) K) t => fderiv ℂ (P p) t (v t)
  have hD (p : MvPolynomial (Fin n) K) : RegularOverAlgebraics g (D p) := by
    apply (sum Finset.univ fun i => (polynomial (pderiv i p)).mul (hv i)).congr
    filter_upwards [hg.eventually_analyticAt] with t ht
    rw [show D p t = _ from fderiv_value p ht (v t)]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_apply ht.differentiableAt]
    rfl
  have ha := hf.analyticAt hg
  obtain ⟨p, q, h⟩ := hf
  have hq : ∀ᶠ t in 𝓝 (0 : Vec d), P q t ≠ 0 := h.mono fun _ ht => ht.1
  have he : (fun t => f t * P q t) =ᶠ[𝓝 0] P p := h.mono fun _ ht => (eq_div_iff ht.1).mp ht.2
  have hQ : AnalyticAt ℂ (P q) 0 := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hg) q
  have hi : RegularOverAlgebraics g (fun t => 1 / P q t) := by
    refine ⟨1, q, hq.mono fun _ ht => ⟨ht, ?_⟩⟩
    rw [eval₂_one]
    rfl
  have hn : RegularOverAlgebraics g (fun t => -f t) := by
    refine ⟨-p, q, h.mono fun _ ht => ⟨ht.1, ?_⟩⟩
    simp only [eval₂_neg, ht.2, neg_div]
  apply (((hD p).add (hn.mul (hD q))).mul hi).congr
  filter_upwards [ha.eventually_analyticAt, hQ.eventually_analyticAt, hq, he.eventuallyEq_nhds]
    with t ht ht' hne he'
  have hmul : f t * D q t + P q t * fderiv ℂ f t (v t) = D p t := by
    have h' := he'.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_fun_mul ht.differentiableAt ht'.differentiableAt] at h'
    exact DFunLike.congr_fun h' (v t)
  rw [mul_one_div, div_eq_iff hne, ← hmul]
  ring

end Coordinates.RegularOverAlgebraics

namespace Specialization.Chart.Regular

variable {n d r : ℕ} {x : Vec n} {C : Chart x d} (hc : C.Regular) {f : Vec d → ℂ}

include hc

/-- Every fixed direction with algebraic coordinates differentiates
regular functions to regular functions on this chart. -/
theorem directional_of_regular (hf : RegularOverAlgebraics C.g f) (v : Vec d)
    (hv : ∀ j, IsAlgebraic ℚ (v j)) :
    RegularOverAlgebraics C.g (fun t => fderiv ℂ f t v) :=
  hf.directional C.analytic (hc v hv)

theorem partial_of_regular (hf : RegularOverAlgebraics C.g f) (k : Fin d) :
    RegularOverAlgebraics C.g (fun t => fderiv ℂ f t (Pi.single k 1)) :=
  hf.directional C.analytic (hc.partial k)

theorem derivativeAt {σ : Vec d → Mat r}
    (hσ : ∀ i j, RegularOverAlgebraics C.g (fun t => σ t i j)) (k : Fin d) (i j : Fin r) :
    RegularOverAlgebraics C.g (fun t => Coordinates.derivativeAt σ t (Pi.single k 1) i j) :=
  hc.partial_of_regular (hσ i j) k

end Specialization.Chart.Regular
end ZilberPink
