import ZilberPink.OWAlternating
import ZilberPink.ODOrbit

/-!
# Necessity of the scalar tests for projective descent

If every arithmetic conjugate of a tensor line is reachable,
its alternating ratios are algebraic. The same holds on every
tensor power. Invertibility of the given matrix is not needed
in this direction.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {α β ι : Type} {l : ℕ}

theorem repeated_smul (b : ℂ) (x : Copies ι α β) (l : ℕ) :
    repeated l (b • x) = b ^ l • repeated l x := by
  ext j t
  simp [repeated, joined, Finset.prod_mul_distrib]

theorem alternate_repeated_map (σ : ℂ ≃+* ℂ) (x : Copies ι α β)
    (p : Fin l → β × Equiv.Perm α) :
    alternate p (repeated l (fun j => σ ∘ x j)) = σ ∘ alternate p (repeated l x) := by
  funext t
  simp only [Function.comp_apply, alternate_repeated]
  exact (congrFun (map_wedge σ.toRingHom (permuted x) p) _).symm

variable [Fintype ι] [Fintype α] [DecidableEq α] {x y : Copies ι α β}

theorem LineMoves.repeated {A : Matrix ι ι ℂ} (h : LineMoves x y A) (m : ℕ) :
    LineMoves (repeated m x) (repeated m y) A := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨b ^ m, pow_ne_zero _ hb, by rw [← repeated_act, he, repeated_smul]⟩

theorem algebraicRatios_of_move
    (h : ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, LineMoves x (fun j => σ ∘ x j) A) :
    AlgebraicRatios x := by
  apply (algebraicRatios_iff_alternate x).mpr
  intro l p q a hp hq
  obtain ⟨t, ht⟩ : ∃ t, alternate p (repeated l x) t ≠ 0 := by
    by_contra! he
    exact hp (funext he)
  have hf (σ : ArithmeticAut) : σ a = a := by
    obtain ⟨A, hA⟩ := h σ
    obtain ⟨b, hb, he⟩ := hA.repeated l
    have hu : alternate q (act A (repeated l x)) = a • alternate p (act A (repeated l x)) := by
      rw [alternate_act, alternate_act, hq, Matrix.mulVec_smul]
    rw [he, map_smul, map_smul] at hu
    have hc (s : Fin l → β × Equiv.Perm α) :
        alternate s (repeated l (fun j => σ ∘ x j)) = σ ∘ alternate s (repeated l x) :=
      alternate_repeated_map σ.toRingEquiv x s
    rw [hc, hc, hq] at hu
    have hh := congrFun hu t
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at hh
    have hn : σ (alternate p (repeated l x) t) ≠ 0 := by simpa using ht
    apply mul_right_cancel₀ hn
    apply mul_left_cancel₀ hb
    exact hh.trans (mul_left_comm _ _ _)
  apply algebraic_of_finite_orbit
  exact (Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact hf σ)

theorem algebraicRatios_repeated_of_move
    (h : ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, LineMoves x (fun j => σ ∘ x j) A) (m : ℕ) :
    AlgebraicRatios (repeated m x) := by
  apply algebraicRatios_of_move
  intro σ
  obtain ⟨A, hA⟩ := h σ
  refine ⟨A, ?_⟩
  have he : repeated m (fun j => σ ∘ x j) = fun j => σ ∘ repeated m x j :=
    joined_map (fun _ : Fin m => x) σ.toRingEquiv
  rw [← he]
  exact hA.repeated m

end

end ZilberPink.OrbitDescent
