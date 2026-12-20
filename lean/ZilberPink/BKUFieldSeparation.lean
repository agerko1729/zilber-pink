import ZilberPink.ABRBounds
import ZilberPink.BKUFieldCone
import ZilberPink.BKUFieldConjugate
import ZilberPink.BKUFieldFailure
import ZilberPink.GaugeGenericTuple

/-!
# First-order separation from every conjugate line over the same base

A polynomial row with a simple zero cuts out a hyperplane in each
nearby fiber where the row is nonzero. On arbitrarily close arithmetic
conjugates of the base, the transported vector stays at distance at
least proportional to the base displacement from this hyperplane.
The hyperplane contains every scalar multiple of every conjugate
vector lying over that base point.
-/

namespace ZilberPink.Coordinates

open Filter Specialization
open scoped Topology
noncomputable section

variable {m n r : ℕ} {z : Vec n} {f : Vec m → ℂ} {v : Vec m}

private theorem scalar_displacement (C : Chart z m) (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0)
    (hd : fderiv ℂ f 0 v ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in 𝓝 0, ε * dist (C.g t) (C.g 0) < ‖f t‖ ∧
      ∃ σ : ArithmeticAut, C.g t = σ ∘ C.g 0 := by
  let F : Vec m → Vec 1 := fun t _ => f t
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun _ => hf
  have he : F 0 = 0 := funext fun _ => h₀
  have hn : fderiv ℂ F 0 ≠ 0 := by
    intro h
    have hj := DFunLike.congr_fun (fderiv_apply ha.differentiableAt (0 : Fin 1)) v
    change fderiv ℂ f 0 v = fderiv ℂ F 0 v 0 at hj
    rw [h] at hj
    exact hd hj
  obtain ⟨j, ε, hε, h⟩ := FieldCone.frequently_im_dist ha (by rw [he, star_zero]) hn C.analytic
  have hi : ∃ᶠ t in 𝓝 0, ε * dist (C.g t) (C.g 0) < ‖f t‖ :=
    h.mono fun t ht => ht.trans_le (Complex.abs_im_le_norm (f t))
  have ho : ∀ᶠ t in 𝓝 0, ε * dist (C.g t) (C.g 0) < ‖f t‖ →
      ∀ᶠ s in 𝓝 t, ε * dist (C.g s) (C.g 0) < ‖f s‖ := by
    filter_upwards [C.analytic.eventually_analyticAt, hf.eventually_analyticAt] with t ht hu h
    exact (continuousAt_const.mul (ht.continuousAt.dist continuousAt_const)).eventually_lt
      hu.continuousAt.norm h
  refine ⟨ε, hε, (C.frequently_conjugate ho hi).mono ?_⟩
  rintro t ⟨ht, σ, hσ⟩
  exact ⟨ht, σ, by rw [C.center]; exact hσ⟩

namespace FieldLinear

local notation "K" => algebraicClosure ℚ ℂ

variable {u : Vec m → Vec r}

/-- One homogeneous equation separates the section from its entire
fiberwise zero set along arbitrarily close arithmetic conjugates. -/
theorem separation_of_simple_zero (C : Chart z m) (hu : AnalyticAt ℂ u 0)
    (p : Fin r → MvPolynomial (Fin n) K)
    (h₀ : (fun j => value (C.g 0) (p j)) ⬝ᵥ u 0 = 0)
    (hd : fderiv ℂ (fun t => (fun j => value (C.g t) (p j)) ⬝ᵥ u t) 0 v ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, C.g t = σ ∘ C.g 0) ∧
      ∀ w : Vec r, (fun j => value (C.g t) (p j)) ⬝ᵥ w = 0 →
        ε * dist (C.g t) (C.g 0) < dist (u t) w := by
  let b : Vec m → Vec r := fun t j => value (C.g t) (p j)
  have hb : AnalyticAt ℂ b 0 :=
    analyticAt_pi_iff.mpr fun j => (RegularOverAlgebraics.polynomial (p j)).analyticAt C.analytic
  have hf : AnalyticAt ℂ (fun t => b t ⬝ᵥ u t) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_pi_iff.mp hb j).fun_mul (analyticAt_pi_iff.mp hu j)
  obtain ⟨η, hη, h⟩ := scalar_displacement C hf h₀ hd
  let B := r * ‖b 0‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hl : ∀ᶠ t in 𝓝 0, (r : ℝ) * ‖b t‖ < B :=
    (continuousAt_const.mul hb.continuousAt.norm).eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨η / B, div_pos hη hB, (h.and_eventually hl).mono ?_⟩
  rintro t ⟨⟨ht, hc⟩, hl⟩
  refine ⟨hc, fun w hw => ?_⟩
  change b t ⬝ᵥ w = 0 at hw
  have hh := Tensor.norm_dot_le (b t) (u t - w)
  rw [dotProduct_sub, hw, sub_zero, Fintype.card_fin, ← dist_eq_norm] at hh
  rw [div_mul_eq_mul_div, div_lt_iff₀ hB, mul_comm (dist (u t) w) B]
  exact ht.trans_le (hh.trans (mul_le_mul_of_nonneg_right hl.le dist_nonneg))

theorem conjugate_annihilated (p : Fin r → MvPolynomial (Fin n) K) {w : Vec r}
    (h : (fun j => value z (p j)) ⬝ᵥ w = 0) (τ : ArithmeticAut) (a : ℂ) :
    (fun j => value (τ ∘ z) (p j)) ⬝ᵥ (a • (τ ∘ w)) = 0 := by
  have he (j : Fin r) : value (τ ∘ z) (p j) = τ (value z (p j)) :=
    GaugeDescent.value_act z (p j) τ
  have ht : (fun j => value (τ ∘ z) (p j)) ⬝ᵥ (τ ∘ w) = 0 := by
    simpa only [dotProduct, he, Function.comp_apply, map_sum, map_mul, map_zero] using congrArg τ h
  rw [dotProduct_smul, ht, smul_zero]

end FieldLinear

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {s : ℕ} {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x s} {V : Variation M r}
    {D : V.ArithmeticPatch L} {P : ProjectiveModel.FieldProjection hM L} {u : Vec r}

/-- The lower bound is simultaneous in the choice of field automorphism
over the displaced base and in the scalar multiplying the fiber vector. -/
theorem LinearFailure.frequently_separated (h : D.LinearFailure P u) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, P.C.g t = σ ∘ P.C.g 0) ∧
      ∀ τ : ArithmeticAut, P.C.g t = τ ∘ P.C.g 0 → ∀ a : ℂ,
        ε * dist (P.C.g t) (P.C.g 0) < dist (D.transported P u t) (a • (τ ∘ D.transported P u 0)) := by
  obtain ⟨i, p, h₀, hd⟩ := h
  obtain ⟨ε, hε, ht⟩ := FieldLinear.separation_of_simple_zero P.C (D.solves_transported P u).1 p h₀ hd
  refine ⟨ε, hε, ht.mono ?_⟩
  rintro t ⟨hc, hs⟩
  refine ⟨hc, fun τ hτ a => hs _ ?_⟩
  rw [hτ]
  exact FieldLinear.conjugate_annihilated p h₀ τ a

end Variation.ArithmeticPatch
end
end ZilberPink.Coordinates
