import ZilberPink.BKUSymmetrySpace
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Propagation of a filtration-preserving equation

If the coefficient and the forcing term of a commutator equation
preserve a fixed filtration, the solution does too, provided that
its initial value does.
-/

namespace ZilberPink.Fuchsian.CurveSymmetry

open Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {x : ℂ} {X B F : ℂ → Mat r}

private theorem iterated_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : Mat r →L[ℂ] E) (h : AnalyticAt ℂ X x) (n : ℕ) :
    iteratedDeriv n (L ∘ X) x = L (iteratedDeriv n X x) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    have hd : deriv (L ∘ X) =ᶠ[𝓝 x] L ∘ deriv X :=
      h.eventually_analyticAt.mono fun t ht => (L.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',hd.iteratedDeriv_eq n]
    exact ih h.deriv

private theorem parabolic_iff_iterated (a : Fin r → ℤ) (h : AnalyticAt ℂ X x) :
    (∀ᶠ t in 𝓝 x, X t ∈ parabolicSpace a 1) ↔ ∀ n, iteratedDeriv n X x ∈ parabolicSpace a 1 := by
  let L := LinearMap.toContinuousLinearMap (lowerCoordinates a 1)
  have he (T : Mat r) : T ∈ parabolicSpace a 1 ↔ L T = 0 := (lowerCoordinates_eq_zero_iff a 1 T (by simp)).symm
  simp_rw [he]
  constructor
  · intro hh n
    change (L ∘ X) =ᶠ[𝓝 x] 0 at hh
    rw [← iterated_linear L h,hh.iteratedDeriv_eq n,iteratedDeriv_const_zero]
  intro hh
  have ha := (L.analyticAt _).comp h
  change ∀ᶠ t in 𝓝 x, (L ∘ X) t = 0
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  obtain ⟨k,hk⟩ := ENat.exists_nat_gt hn
  apply hk.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr ?_)
  intro i _
  exact (iterated_linear L h i).trans (hh i)

theorem parabolic_equation (a : Fin r → ℤ) (hX : AnalyticAt ℂ X x) (hB : AnalyticAt ℂ B x)
    (hF : AnalyticAt ℂ F x) (hx : X x ∈ parabolicSpace a 1)
    (hb : ∀ᶠ t in 𝓝 x, B t ∈ parabolicSpace a 1) (hf : ∀ᶠ t in 𝓝 x, F t ∈ parabolicSpace a 1)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt X (B t * X t - X t * B t + F t) t) :
    ∀ᶠ t in 𝓝 x, X t ∈ parabolicSpace a 1 := by
  let P := parabolicSpace a 1
  have hm (C D : Mat r) (hc : C ∈ P) (hd : D ∈ P) : C * D ∈ P := by
    intro p v hv
    rw [← Matrix.mulVec_mulVec]
    exact hc p _ (hd p v hv)
  have hu := (parabolic_iff_iterated a hB).mp hb
  have hv := (parabolic_iff_iterated a hF).mp hf
  have he : deriv X =ᶠ[𝓝 x] fun t => B t * X t - X t * B t + F t := hd.mono fun _ h => h.deriv
  apply (parabolic_iff_iterated a hX).mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hx
    | succ n =>
      have ha := hB.fun_mul hX
      have hc := hX.fun_mul hB
      erw [iteratedDeriv_succ',he.iteratedDeriv_eq n,
        iteratedDeriv_fun_add (ha.fun_sub hc).contDiffAt hF.contDiffAt,
        iteratedDeriv_fun_sub ha.contDiffAt hc.contDiffAt,
        iteratedDeriv_fun_mul hB.contDiffAt hX.contDiffAt,iteratedDeriv_fun_mul hX.contDiffAt hB.contDiffAt]
      refine P.add_mem (P.sub_mem (P.sum_mem ?_) (P.sum_mem ?_)) (hv n)
      · intro i hi
        rw [← nsmul_eq_mul]
        exact hm _ _ (P.nsmul_mem (hu i) _) (ih (n-i) (by omega))
      intro i hi
      rw [← nsmul_eq_mul]
      exact hm _ _ (P.nsmul_mem (ih i (Finset.mem_range.mp hi)) _) (hu (n-i))

end
end ZilberPink.Fuchsian.CurveSymmetry
