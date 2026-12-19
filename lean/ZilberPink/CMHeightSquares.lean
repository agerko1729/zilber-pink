import ZilberPink.ComplexRational
import ZilberPink.LieSubpower

/-!
# Bounded integral directions for square roots of integers

Within an automorphism-invariant subspace a matrix whose entries
square to integers lies in the span of small integral matrices.
A field automorphism acting by different signs splits the support.
If every action is scalar, multiplying by a nonzero entry makes
every coordinate a rational algebraic integer.
-/

namespace ZilberPink.Legendre.CM

noncomputable section

open Coordinates Set
variable {r : ℕ}

def IntSquare (z : ℂ) : Prop := ∃ d : ℤ, z^2 = (d:ℂ)

theorem IntSquare.sign {z : ℂ} (h : IntSquare z) (σ : ℂ ≃+* ℂ) : σ z = z ∨ σ z = -z := by
  obtain ⟨d,hd⟩ := h
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow,hd,map_intCast]

theorem IntSquare.mul {z v : ℂ} (hz : IntSquare z) (hv : IntSquare v) : IntSquare (z*v) := by
  obtain ⟨d,hd⟩ := hz
  obtain ⟨c,hc⟩ := hv
  exact ⟨d*c,by rw [mul_pow,hd,hc,Int.cast_mul]⟩

theorem IntSquare.intCast (d : ℤ) : IntSquare (d:ℂ) := ⟨d^2,by simp⟩

theorem IntSquare.integer {z : ℂ} (h : IntSquare z) (he : ∀ σ : ℂ ≃+* ℂ, σ z = z) :
    ∃ d : ℤ, (d:ℂ) = z := by
  obtain ⟨q,rfl⟩ := rational_of_fixed he
  obtain ⟨d,hd⟩ := h
  have hi : IsIntegral ℤ q := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [show q^2 = (d:ℚ) by exact_mod_cast hd]
    exact isIntegral_algebraMap (A := ℚ) (x := d)
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨u,by rw [← hu]; simp⟩

def smallIntegral (L : Submodule ℂ (Mat r)) (H : ℝ) : Set (Matrix (Fin r) (Fin r) ℤ) :=
  {T | T.map (Int.castRingHom ℂ) ∈ L ∧ ∀ i j, ‖(T i j:ℂ)‖ ≤ H}

theorem mem_span_smallIntegral (L : Submodule ℂ (Mat r)) (H : ℝ)
    (hL : ∀ (σ : ℂ ≃+* ℂ) X, X ∈ L → X.map σ ∈ L) {X : Mat r} (hx : X ∈ L)
    (hs : ∀ i j, IntSquare (X i j)) (hb : ∀ i j, ‖X i j‖ ≤ H) :
    X ∈ Submodule.span ℂ ((fun T => T.map (Int.castRingHom ℂ)) '' smallIntegral L (H^2)) := by
  classical
  let V := Submodule.span ℂ ((fun T => T.map (Int.castRingHom ℂ)) '' smallIntegral L (H^2))
  suffices ∀ (s : Finset (Fin r × Fin r)) (A : Mat r), A ∈ L →
      (∀ i j, IntSquare (A i j)) → (∀ i j, ‖A i j‖ ≤ H) → (∀ i j, A i j ≠ 0 → (i,j) ∈ s) → A ∈ V from
    this Finset.univ X hx hs hb (fun _ _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro A hA hs hb ha
    by_cases hn : A = 0
    · exact hn.symm ▸ V.zero_mem
    obtain ⟨u,v,huv⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! he
      exact hn (Matrix.ext he)
    have hH := (norm_nonneg _).trans (hb u v)
    by_cases he : ∀ σ : ℂ ≃+* ℂ, A.map σ = A ∨ A.map σ = -A
    · have ht (i j) : ∃ d : ℤ, (d:ℂ) = A u v * A i j := by
        apply ((hs u v).mul (hs i j)).integer
        intro σ
        rw [map_mul]
        change (A.map σ) u v * (A.map σ) i j = _
        rcases he σ with h|h <;> rw [h]
        exact neg_mul_neg _ _
      choose T hT using ht
      let B : Matrix (Fin r) (Fin r) ℤ := T
      have ht' : B.map (Int.castRingHom ℂ) = A u v • A := Matrix.ext hT
      apply (V.smul_mem_iff huv).mp
      apply Submodule.subset_span
      refine ⟨B,⟨ht'.symm ▸ L.smul_mem _ hA,fun i j => ?_⟩,ht'⟩
      rw [show (B i j:ℂ) = _ from hT i j,norm_mul,pow_two]
      exact mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) hH
    push Not at he
    obtain ⟨σ,hp,hm⟩ := he
    have hsmall (B : Mat r) (hB : B ∈ L) (heq : ∀ i j, B i j = 0 ∨ B i j = A i j)
        (hneq : B ≠ A) : B ∈ V := by
      obtain ⟨i,j,hij⟩ : ∃ i j, B i j ≠ A i j := by
        by_contra! hh
        exact hneq (Matrix.ext hh)
      have hz := (heq i j).resolve_right hij
      have ht := ha i j (hz ▸ hij.symm)
      apply ih (s.erase (i,j)) (Finset.erase_ssubset ht) B hB
      · intro k l
        rcases heq k l with h|h
        · exact ⟨0,by simp [h]⟩
        · rw [h]; exact hs k l
      · intro k l
        rcases heq k l with h|h
        · simpa [h] using hH
        · rw [h]; exact hb k l
      · intro k l h
        refine Finset.mem_erase.mpr ⟨?_,ha k l ((heq k l).resolve_left h ▸ h)⟩
        rintro ⟨⟩
        exact h hz
    let B := (2:ℂ)⁻¹ • (A + A.map σ)
    let C := A - B
    have hB := L.smul_mem (2:ℂ)⁻¹ (L.add_mem hA (hL σ _ hA))
    have heq (i j) : B i j = 0 ∨ B i j = A i j := by
      change 2⁻¹ * (A i j + σ (A i j)) = 0 ∨ 2⁻¹ * (A i j + σ (A i j)) = A i j
      rcases (hs i j).sign σ with h|h
      · right; rw [h]; ring
      · left; rw [h,add_neg_cancel,mul_zero]
    have hp' : B ≠ A := by
      intro h
      apply hp
      ext i j
      have hh : 2⁻¹ * (A i j + σ (A i j)) = A i j := congrArg (fun M : Mat r => M i j) h
      change σ (A i j) = A i j
      linear_combination 2*hh
    have hm' : C ≠ A := by
      intro h
      apply hm
      ext i j
      have hh : A i j - 2⁻¹ * (A i j + σ (A i j)) = A i j := congrArg (fun M : Mat r => M i j) h
      change σ (A i j) = -A i j
      linear_combination -2*hh
    have hC : C ∈ V := hsmall C (L.sub_mem hA hB) (by
      intro i j
      rcases heq i j with h|h <;> simp [C,h]) hm'
    exact sub_add_cancel A B ▸ V.add_mem hC (hsmall B hB heq hp')

end
end ZilberPink.Legendre.CM
