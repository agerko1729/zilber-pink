import ZilberPink.HeckeExcessSystem

/-!
# Simultaneous linear tests for any finite set of polynomial trajectories
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Filter MvPolynomial
open scoped Topology
noncomputable section
variable {k : ℕ} {J : Type} [Fintype J] (p : J → MvPolynomial (Fin k) ℂ)

private theorem row_tests (n : ℕ) :
    ∃ (f : J → MvPolynomial (Index k) ℂ) (g : MvPolynomial (Index k) ℂ), ∀ G : Family k,
      eval (state G 0) g ≠ 0 ∧ ∀ j,
        iteratedDeriv n (fun t => eval (values G t) (p j)) 0 * eval (state G 0) g = eval (state G 0) (f j) := by
  classical
  choose f g h using fun j => ((Expr.polynomial value_term (p j)).iterate analytic_state system_diff n).ratio
  let d := ∏ i, g i
  let u j := ∏ i ∈ Finset.univ.erase j, g i
  have he (j) : u j * g j = d := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  refine ⟨fun j => u j * f j,d,fun G => ⟨?_,fun j => ?_⟩⟩
  · simp only [d,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (h j G).1
  have hr := (h j G).2
  rw [hr,←he j,map_mul,map_mul]
  field_simp [(h j G).1]

theorem linear_tests :
    ∃ f : ℕ → J → MvPolynomial (Index k) ℂ, ∀ (G : Family k) (c : J → ℂ),
      Vanishes (∑ j, c j • p j) G ↔ ∀ n, ∑ j, c j * eval (state G 0) (f n j) = 0 := by
  choose f g h using row_tests p
  refine ⟨f,fun G c => ?_⟩
  let u := fun t => eval (values G t) (∑ j, c j • p j)
  have ha : AnalyticAt ℂ u 0 := (Expr.polynomial value_term _).analytic analytic_state G
  have he : u = fun t => ∑ j, c j * eval (values G t) (p j) := by
    funext t
    change (aeval (values G t)) (∑ j, c j • p j) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  have hb (j) : AnalyticAt ℂ (fun t => c j * eval (values G t) (p j)) 0 :=
    analyticAt_const.mul ((Expr.polynomial value_term (p j)).analytic analytic_state G)
  have hv (n) : iteratedDeriv n u 0 * eval (state G 0) (g n) = ∑ j, c j * eval (state G 0) (f n j) := by
    rw [he,iteratedDeriv_fun_sum (fun j _ => (hb j).contDiffAt),Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [iteratedDeriv_const_mul_field,mul_assoc,(h n G).2]
  constructor
  · intro hu n
    rw [←hv,(show u =ᶠ[𝓝 0] (0 : ℂ → ℂ) from hu).iteratedDeriv_eq n,iteratedDeriv_const_zero,zero_mul]
  intro hh
  exact Fuchsian.FilteredLine.DifferentialTests.germ_zero ha fun n =>
    (mul_eq_zero.mp ((hv n).trans (hh n))).resolve_right (h n G).1

end
end ZilberPink.Legendre.HeckeExcess
