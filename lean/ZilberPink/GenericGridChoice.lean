import ZilberPink.GenericGridCost

/-!
# A separated choice in each polydisk of moderate inverse radius
-/

namespace ZilberPink.Precision.GenericGrid

open Filter Coordinates MvPolynomial Separation
noncomputable section

variable {n d : ℕ} {l : Filter ℕ} {u b r : ℕ → ℕ} {g : ℝ}

def Uniform (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) (x : ℕ → Vec d) : Prop :=
  ∀ b : ℕ → ℕ, Subpower l b u → ∃ M : ℕ → ℝ, (∀ a, 0 < M a) ∧ Moderate l u g (fun a => (M a : ℂ)) ∧
    ∀ᶠ a in l, ∀ p ∈ tests (Fin d) (b a), ‖eval (x a) p‖ ≤ M a ∧ (p ≠ 0 → (M a)⁻¹ ≤ ‖eval (x a) p‖)

theorem exists_uniform_dyadic (hu : 0 ≤ g ∧ Tendsto u l atTop) (hr : Moderate l u g (fun a => (2 : ℂ) ^ r a))
    {x : ℕ → Vec d} (hx : ∀ i, Moderate l u g (fun a => x a i)) :
    ∃ y : ℕ → Vec d, (∀ a, dist (y a) (x a) < 4*(2:ℝ)⁻¹ ^ r a) ∧ Uniform l u g y := by
  choose y hy he using fun a => exists_uniformly_separated_forms (x a) (r a)
  refine ⟨y,fun a => (dist_pi_lt_iff (by positivity)).mpr (hy a),fun b hb => ?_⟩
  have hm (i) : Moderate l u g (fun a => y a i) := by
    have he : Moderate l u g (fun a => y a i - x a i) := by
      refine (moderate_const hu 4).of_norm_le (.of_forall fun a => ?_)
      rw [← dist_eq_norm]
      refine (hy a i).le.trans ?_
      have ht : (2:ℝ)⁻¹ ^ r a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      norm_num
      linarith
    simpa only [sub_add_cancel] using he.add hu (hx i)
  obtain ⟨M,hM,hm,h⟩ := moderate_test_upper hu hb hm
  let c := fun a => b a + 2 * b a ^ 3
  have hc : Subpower l c u := Subpower.add hu.2 hb ((subpower_const hu.2 2).mul (hb.pow 3))
  let A := fun a => (2:ℝ)^gridCost (r a) d (c a)
  have hA (a) : 0 < A a := by unfold A; positivity
  have hh : Moderate l u g (fun a => (A a:ℂ)) := by
    simpa only [A,Complex.ofReal_pow,Complex.ofReal_ofNat] using moderate_gridCost (d:=d) hu hc hr
  refine ⟨M + A, fun a => add_pos_of_nonneg_of_pos (hM a) (hA a),?_,.of_forall fun a p hp => ?_⟩
  · simpa only [Pi.add_apply,Complex.ofReal_add] using hm.add hu hh
  refine ⟨(h a p hp).trans (le_add_of_nonneg_right (hA a).le),fun hn => ?_⟩
  refine (inv_anti₀ (hA a) (le_add_of_nonneg_left (hM a))).trans ?_
  simpa only [A,inv_pow] using he a (c a) p (tests_subset _ _ hp) hn

end
end ZilberPink.Precision.GenericGrid
