import ZilberPink.CuspBranchesPolygon

/-!
# Lower terms of a two-variable polynomial
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

open AtInfinity

def size (x : ℂ) : ℝ := max 1 ‖x‖

theorem one_le_size (x : ℂ) : 1 ≤ size x := le_max_left _ _
theorem norm_le_size (x : ℂ) : ‖x‖ ≤ size x := le_max_right _ _
theorem size_pos (x : ℂ) : 0 < size x := zero_lt_one.trans_le (one_le_size x)

variable {I : Type} [Fintype I] {d e : I → ℕ} {p q : ℕ}

def Lower (d e : I → ℕ) (p q : ℕ) (R : Bivar) : Prop := ∀ i j, (R.coeff i).coeff j ≠ 0 → Below d e p q i j

theorem Lower.twist {R : Bivar} (h : Lower d e p q R) (σ : ℂ ≃+* ℂ) :
    Lower d e p q (AtInfinity.twist σ R) := by
  intro i j hij
  apply h i j
  intro he
  apply hij
  rw [AtInfinity.twist,Polynomial.coeff_map]
  change ((R.coeff i).map σ.toRingHom).coeff j = 0
  rw [Polynomial.coeff_map,he,map_zero]

def Small (d e : I → ℕ) (p q : ℕ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, ‖modulus n‖ ≤ size x * size y →
    A*(n:ℝ)^k * ‖f x y‖ < envelope d e p q (size x) (size y)

private theorem small_zero : Small d e p q (fun _ _ => 0) := by
  intro _ _ _
  refine .of_forall fun _ x y _ => ?_
  rw [norm_zero,mul_zero]
  exact envelope_pos _ _ _ _ (size_pos x) (size_pos y)

private theorem small_add {f g : ℂ → ℂ → ℂ} (hf : Small d e p q f) (hg : Small d e p q g) :
    Small d e p q (fun x y => f x y + g x y) := by
  intro A hA k
  filter_upwards [hf (2*A) (by positivity) k,hg (2*A) (by positivity) k] with n hf hg x y hxy
  have h := mul_le_mul_of_nonneg_left (norm_add_le (f x y) (g x y)) (show 0 ≤ A*(n:ℝ)^k by positivity)
  linarith only [h,hf x y hxy,hg x y hxy]

private theorem small_sum {J : Type} (s : Finset J) (f : J → ℂ → ℂ → ℂ) (hf : ∀ i, Small d e p q (f i)) :
    Small d e p q (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (small_zero (d:=d) (e:=e) (p:=p) (q:=q))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using small_add (hf i) ih

private theorem small_term {i j : ℕ} {c : ℂ} (h : c ≠ 0 → Below d e p q i j) :
    Small d e p q (fun x y => c*(x^i*y^j)) := by
  by_cases hc : c = 0
  · simpa [hc] using (small_zero (d:=d) (e:=e) (p:=p) (q:=q))
  intro A hA k
  filter_upwards [(h hc).small (A*‖c‖) k] with n hn x y hxy
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  apply lt_of_le_of_lt _ (hn _ _ (one_le_size x) (one_le_size y) hxy)
  rw [show A*(n:ℝ)^k*(‖c‖*(‖x‖^i*‖y‖^j)) = (A*‖c‖)*(n:ℝ)^k*(‖x‖^i*‖y‖^j) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size x) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size y) _) (by positivity) (pow_nonneg (size_pos x).le _)) (by positivity)

theorem Lower.small {R : Bivar} (h : Lower d e p q R) : Small d e p q (value R) := by
  have he : value R = fun x y => ∑ i : Fin (R.natDegree+1), ∑ j : Fin (innerDegree R+1),
      (R.coeff i.val).coeff j.val * (x^i.val*y^j.val) := by
    funext x y
    exact value_eq_sum _ _ R le_rfl (degree_le_inner R) _ _
  rw [he]
  exact small_sum _ _ fun i => small_sum _ _ fun j => small_term (h i.val j.val)

end
end ZilberPink.Legendre.CuspBranches
