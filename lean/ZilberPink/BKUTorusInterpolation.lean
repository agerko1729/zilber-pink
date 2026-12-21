import ZilberPink.BKUTorusGrid

/-!
# Separating one matrix in a finite orbit

Choose one distinguishing entry for each other matrix. With
complex parameters the resulting product selects the chosen
matrix. With integer parameters it respects field automorphisms.
-/

namespace ZilberPink.Coordinates.RankZeroTorus

open Set MvPolynomial
noncomputable section

variable {r : ℕ} {κ : Type} [Fintype κ]

theorem interpolate (T : κ → Mat r) (hi : Function.Injective T) (k : κ) (z : Bool → ℂ) :
    ∃ (ι : Type) (p : Bool → κ → MvPolynomial ι ℂ) (x : ι → ℂ),
      (∀ b, eval x (p b k) = z b) ∧ (∀ b i, i ≠ k → eval x (p b i) = 1) ∧
      ∀ y, (∀ t, ∃ n : ℤ, (n:ℂ) = y t) → ∀ (σ : ℂ ≃+* ℂ) b i j,
        (T i).map σ = T j → eval y (p b j) = σ (eval y (p b i)) := by
  classical
  let J := {i : κ // i ≠ k}
  have hc (j : J) : ∃ l m, T k l m ≠ T j.1 l m := by
    by_contra! h
    exact j.2 (hi (Matrix.ext h).symm)
  choose l m he using hc
  let a := fun i j => T i (l j) (m j)
  let d := ∏ j : J, (a k j - a j.1 j)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (he j)
  let ι := Bool ⊕ J
  let p (b : Bool) (i : κ) : MvPolynomial ι ℂ :=
    1 + X (Sum.inl b) * ∏ j : J, (C (a i j) - X (Sum.inr j))
  let x : ι → ℂ := Sum.elim (fun b => (z b-1)/d) (fun j => a j.1 j)
  have ev (b i) (y : ι → ℂ) :
      eval y (p b i) = 1 + y (Sum.inl b) * ∏ j : J, (a i j - y (Sum.inr j)) := by
    simp only [p,map_add,map_one,map_mul,map_prod,map_sub,eval_X,eval_C]
  refine ⟨ι,p,x,?_,?_,?_⟩
  · intro b
    rw [ev]
    change 1 + (z b-1)/d * d = z b
    rw [div_mul_cancel₀ _ hd,add_sub_cancel]
  · intro b i hik
    have h : (∏ j : J, (a i j - x (Sum.inr j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨i,hik⟩ : J)) (sub_self _)
    rw [ev,h,mul_zero,add_zero]
  intro y hy σ b i j hij
  have hf (t) : σ (y t) = y t := by
    obtain ⟨n,hn⟩ := hy t
    rw [←hn,map_intCast]
  have ht (c) : σ (a i c) = a j c := congrArg (fun U : Mat r => U (l c) (m c)) hij
  simp only [ev,map_add,map_one,map_mul,map_prod,map_sub,ht,hf]

end
end ZilberPink.Coordinates.RankZeroTorus
