import ZilberPink.UniformProjection
import ZilberPink.ChosenModel
import ZilberPink.ArithmeticModel
import ZilberPink.FiniteProjectionTest

/-!
# Uniform elimination on the arithmetic orbit of a fixed tuple

Only the degrees of the rational functions are bounded. The initial
equation on their image can have arbitrary degree.
-/

namespace ZilberPink.ArithmeticOrbit

open Set Coordinates MvPolynomial
noncomputable section

variable {n m : ℕ}

def Vanishes (t : Vec n) (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ σ : ArithmeticAut, eval (σ ∘ t) p = 0

private theorem push_ratios (t z : Vec n) (w : Vec m) (A B : Fin m → MvPolynomial (Fin n) ℂ)
    (h : ∀ (σ : ArithmeticAut) i, eval (σ ∘ t) (B i) ≠ 0 ∧ σ (w i) = eval (σ ∘ t) (A i) / eval (σ ∘ t) (B i))
    (hv : ∀ q, Vanishes t q → eval z q = 0) (hz : ∀ i, eval z (B i) ≠ 0)
    {p : MvPolynomial (Fin m) ℂ} (hp : Vanishes w p) :
    eval (fun i => eval z (A i) / eval z (B i)) p = 0 := by
  let U := {v : Vec n | ∀ i, eval v (B i) ≠ 0}
  let F := fun (v : Vec n) i => eval v (A i) / eval v (B i)
  obtain ⟨q,d,hq⟩ := ProjectiveModel.ratio_of_polynomial U id F (fun i => ⟨A i,B i,fun _ h => ⟨h i,rfl⟩⟩) p
  have hq' : Vanishes t q := by
    intro σ
    obtain ⟨hd,he⟩ := hq (σ ∘ t) (fun i => (h σ i).1)
    rw [show F (σ ∘ t) = σ ∘ w from funext fun i => (h σ i).2.symm,hp σ] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right hd
  exact (hq z hz).2.trans (by rw [id_eq,hv q hq',zero_div])

theorem uniform_ratio_separator (t : Vec n) (m d : ℕ) :
    ∃ N : ℕ, ∀ (w : Vec m) (A B : Fin m → MvPolynomial (Fin n) ℂ),
      (∀ i, (A i).totalDegree ≤ d ∧ (B i).totalDegree ≤ d) →
      (∀ (σ : ArithmeticAut) i, eval (σ ∘ t) (B i) ≠ 0 ∧ σ (w i) = eval (σ ∘ t) (A i) / eval (σ ∘ t) (B i)) →
      ∀ (p : MvPolynomial (Fin m) ℂ) (y : Vec m), Vanishes w p → eval y p ≠ 0 →
        ∃ q : MvPolynomial (Fin m) ℂ, q.totalDegree ≤ N ∧ Vanishes w q ∧ eval y q ≠ 0 := by
  classical
  let V := {p : MvPolynomial (Fin n) ℂ // Vanishes t p}
  obtain ⟨S,hS⟩ := finite_nonzero_tests (fun p : V => p.val)
  obtain ⟨k,hk⟩ := Finite.exists_le (fun p : S => p.val.val.totalDegree)
  let I := (Fin n ⊕ Fin m) ⊕ Fin m
  let c : Fin n → I := fun i => Sum.inl (Sum.inl i)
  let e : Fin m → I := fun i => Sum.inl (Sum.inr i)
  obtain ⟨N,hN⟩ := Elimination.uniform_projection (Fin n ⊕ Fin m) (Fin m) (S ⊕ (Fin m ⊕ Fin m)) (max k (1+d))
  refine ⟨N,fun w A B hd h p y hp hy => ?_⟩
  let f : S ⊕ (Fin m ⊕ Fin m) → MvPolynomial I ℂ := Sum.elim (fun r => rename c r.val.val)
    (Sum.elim (fun i => X (e i) * rename c (B i) - 1) (fun i => X (Sum.inr i) * rename c (B i) - rename c (A i)))
  have hm (a : I) (i : Fin m) : (X a * rename c (B i)).totalDegree ≤ 1+d :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le ((totalDegree_rename_le _ _).trans (hd i).2))
  have hf : ∀ i, (f i).totalDegree ≤ max k (1+d) := by
    rintro (r|i|i)
    · exact (totalDegree_rename_le _ _).trans ((hk r).trans (le_max_left ..))
    · exact ((totalDegree_sub _ _).trans (max_le (hm _ i) (by simp))).trans (le_max_right ..)
    exact ((totalDegree_sub _ _).trans (max_le (hm _ i)
      ((totalDegree_rename_le _ _).trans ((hd i).1.trans (Nat.le_add_left ..))))).trans (le_max_right ..)
  have hv (x : I → ℂ) (hx : ∀ j, eval x (f j) = 0) : eval (x ∘ Sum.inr) p = 0 := by
    let z := x ∘ c
    have hz (q) (hq : Vanishes t q) : eval z q = 0 := by
      by_contra hn
      obtain ⟨r,hr,he⟩ := hS z ⟨q,hq⟩ hn
      apply he
      simpa only [f,Sum.elim_inl,eval_rename] using hx (.inl ⟨r,hr⟩)
    have hB (i) : eval z (B i) ≠ 0 := by
      have hh := hx (.inr (.inl i))
      simp only [f,Sum.elim_inl,Sum.elim_inr,map_sub,map_mul,eval_X,eval_rename,map_one,sub_eq_zero] at hh
      exact right_ne_zero_of_mul (hh.symm ▸ one_ne_zero)
    have he : x ∘ Sum.inr = fun i => eval z (A i) / eval z (B i) := by
      funext i
      apply (eq_div_iff (hB i)).mpr
      simpa only [f,Sum.elim_inr,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero] using hx (.inr (.inr i))
    rw [he]
    exact push_ratios t z w A B h hz hB hp
  obtain ⟨q,hq,he,hv⟩ := hN f hf p y hv hy
  refine ⟨q,hq,fun σ => ?_,hv⟩
  let x := Sum.elim (Sum.elim (σ ∘ t) (fun i => (eval (σ ∘ t) (B i))⁻¹)) (σ ∘ w)
  apply he x
  rintro (r|i|i)
  · simp only [f,Sum.elim_inl,eval_rename]
    exact r.val.property σ
  · simp only [f,Sum.elim_inr,Sum.elim_inl,map_sub,map_mul,eval_X,eval_rename,map_one,sub_eq_zero]
    exact inv_mul_cancel₀ (h σ i).1
  simp only [f,Sum.elim_inr,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero]
  exact (eq_div_iff (h σ i).1).mp (h σ i).2

end
end ZilberPink.ArithmeticOrbit
