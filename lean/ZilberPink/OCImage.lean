import ZilberPink.OCFamily
import ZilberPink.ODImages

/-!
# Specialization in an invariant polynomial image
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial Set

variable {A I : Type} [Finite A] [Finite I]

theorem stable_values_algebraic (P : I → MvPolynomial A ℂ) (p : MvPolynomial A ℂ)
    (hn : ∃ x, eval x p ≠ 0) (h : Stable (values P '' {x | eval x p ≠ 0})) :
    ∃ x, eval x p ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (values P x i) := by
  let u := fun _ : Unit => (Sum.inr : I → A ⊕ I)
  let E := fun _ : Unit => range (fun i => X (Sum.inr i) - rename Sum.inl (P i))
  let d := fun _ : Unit => rename (Sum.inl : A → A ⊕ I) p
  have he : projected u E d = values P '' {x | eval x p ≠ 0} := by
    ext y
    constructor
    · rintro ⟨j, a, ⟨ha, hd⟩, rfl⟩
      refine ⟨a ∘ Sum.inl, ?_, funext fun i => ?_⟩
      · change eval a (rename Sum.inl p) ≠ 0 at hd
        rw [eval_rename] at hd
        exact hd
      have ht := ha _ (mem_range_self i)
      change eval a (X (Sum.inr i) - rename Sum.inl (P i)) = 0 at ht
      rw [map_sub, eval_X, eval_rename, sub_eq_zero] at ht
      exact ht.symm
    rintro ⟨a, ha, rfl⟩
    let b := Sum.elim a (values P a)
    refine ⟨(), b, ⟨?_, ?_⟩, rfl⟩
    · rintro _ ⟨i, rfl⟩
      change eval b (X (Sum.inr i) - rename Sum.inl (P i)) = 0
      rw [map_sub, eval_X, eval_rename, sub_eq_zero]
      rfl
    unfold d
    rw [eval_rename]
    exact ha
  obtain ⟨a, ha⟩ := hn
  have hh : (projected u E d).Nonempty := by rw [he]; exact ⟨_, a, ha, rfl⟩
  obtain ⟨y, hy, hv⟩ := projected_algebraic u E d (he.symm ▸ h) hh
  rw [he] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, hv⟩

end ZilberPink.OrbitDescent
