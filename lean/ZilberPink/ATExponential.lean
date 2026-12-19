import ZilberPink.ATCurve
import ZilberPink.ATStable

/-!
# Zariski tangent vectors exponentiate

For a multiplicative set containing the identity, every
iterated derivative at zero of an equation of the set,
evaluated on the exponential arc, vanishes. Analyticity
gives vanishing on the whole arc.
-/

namespace ZilberPink.Arithmetic

open Coordinates Filter NormedSpace MvPolynomial
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {S : Set (Mat r)} {X : Mat r}

private theorem analytic_curve (X : Mat r) (z : ℂ) : AnalyticAt ℂ (fun t : ℂ => exp (t • X)) z :=
  (exp_analytic _).comp (analyticAt_id.fun_smul analyticAt_const)

theorem Tangent.exp_mem (hx : Tangent ℂ S X) (h₁ : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (t : ℂ) :
    exp (t • X) ∈ frameClosure S := by
  let C := fun z : ℂ => exp (z • X)
  let g := fun (q : MvPolynomial (Fin (r * r)) ℂ) (z : ℂ) => eval (entries (C z)) q
  have hd (p : MvPolynomial (Fin (r * r)) ℂ) (z : ℂ) :
      HasDerivAt (g p) (diffTest p (entries (C z)) (entries (C z * X))) z := by
    apply eval_hasDerivAt (f := fun u => entries (C u)) p
    intro i
    exact (entry i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const X z)
  have hh (n : ℕ) : ∀ p, (∀ A ∈ S, eval (entries A) p = 0) → iteratedDeriv n (g p) 0 = 0 := by
    induction n with
    | zero =>
      intro p hp
      simp only [iteratedDeriv_zero, g, C, zero_smul, exp_zero, hp _ h₁]
    | succ n ih =>
      intro p hp
      obtain ⟨q, hq⟩ := exists_derivative_test X p
      have he : deriv (g p) = g q := funext fun z => (hd p z).deriv.trans (hq _).symm
      rw [iteratedDeriv_succ', he]
      exact ih q (fun A hA => (hq A).trans (hx.translated (hm A hA) hp))
  have hu := Matrix.isUnit_exp (t • X)
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero, MatrixWords.mem_affine_iff_inClosure.mpr ?_⟩
  intro d v p hp
  obtain ⟨q, hq, _⟩ := exists_entry_test v p
  have ha (z : ℂ) : AnalyticAt ℂ (g q) z :=
    (show Differentiable ℂ (g q) from fun u => (hd q u).differentiableAt).analyticAt z
  have htop : analyticOrderAt (g q) 0 = ⊤ := by
    by_contra hn
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt hn
    exact hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr
      (fun i _ => hh i q (fun A hA => (hq A).trans (hp A hA))))
  rw [← hq]
  exact congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 ha).mp htop) t

theorem tangent_iff_lie (h₁ : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) :
    Tangent ℂ S X ↔ X ∈ lie (frameClosure S) := by
  refine ⟨fun h => ?_, tangent_of_mem_lie⟩
  refine ⟨fun t : ℂ => exp (t • X), by simp, Eventually.of_forall (h.exp_mem h₁ hm), ?_⟩
  intro i j
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have hd : HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℂ)
  exact ⟨(p.analyticAt _).comp (analytic_curve X 0), (p.hasFDerivAt.comp_hasDerivAt 0 hd).deriv⟩

end ZilberPink.Arithmetic
