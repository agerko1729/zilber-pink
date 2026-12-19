import Mathlib.GroupTheory.Solvable
import ZilberPink.ABKCommutator
import ZilberPink.ABKBracket
import ZilberPink.MHConjugation
import ZilberPink.MHIndex

/-!
# Virtually solvable groups with perfect algebraic Lie algebra

Every term of the derived series of a solvable subgroup of finite
index must still contain the original Lie algebra after algebraic
closure. The terminal term then forces the group to be finite.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology commutatorElement

variable {r : ℕ} {Γ Δ : Subgroup (RationalChange r)}

private theorem closure_bot_eq_one {A : Mat r} (h : A ∈ matrixClosure ⊥) : A = 1 := by
  ext i j
  let p := MvPolynomial.X (i,j) - MvPolynomial.C ((1 : Mat r) i j)
  have he (B : Mat r) : MatrixWords.eval B p = B i j - (1 : Mat r) i j := by
    simp [p, MatrixWords.eval]
  apply sub_eq_zero.mp
  rw [← he]
  apply h.2 p
  rintro _ ⟨e, he', rfl⟩
  rw [show e = 1 from he', RationalChange.one_l]
  exact (he 1).trans (sub_self _)

private theorem lie_bot_eq_zero {X : Mat r} (h : X ∈ lie (matrixClosure ⊥)) : X = 0 := by
  obtain ⟨f, _, hm, hd⟩ := h
  ext i j
  have he : (fun z => f z i j) =ᶠ[𝓝 0] fun _ => (1 : Mat r) i j :=
    hm.mono fun _ h => congrArg (fun A : Mat r => A i j) (closure_bot_eq_one h)
  rw [← (hd i j).2, he.deriv_eq, deriv_const, Matrix.zero_apply]

private theorem lie_le_derived_step {K : Type*} [Group K] (ρ : K →* RationalChange r) (n : ℕ)
    (hp : derivedSpan (matrixClosure Γ) = lieSpace (rational_matrixClosure Γ))
    (h : lie (matrixClosure Γ) ⊆ lie (matrixClosure ((derivedSeries K n).map ρ))) :
    lie (matrixClosure Γ) ⊆ lie (matrixClosure ((derivedSeries K (n+1)).map ρ)) := by
  let S := (derivedSeries K n).map ρ
  let T := (derivedSeries K (n+1)).map ρ
  have hc : ∀ e ∈ S, ∀ f ∈ S, e * f * e⁻¹ * f⁻¹ ∈ T := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact ⟨e * f * e⁻¹ * f⁻¹, Subgroup.commutator_mem_commutator he hf, by simp⟩
  have ht := (rational_matrixClosure S).derivedSpan_le_of_commutator (rational_matrixClosure T)
    (fun _ ha _ hb => commutator_mem_matrixClosure hc ha hb)
  change lieSpace (rational_matrixClosure Γ) ≤ lieSpace (rational_matrixClosure T)
  rw [← hp]
  apply Submodule.span_le.mpr
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  exact ht (bracket_mem_derivedSpan (h hx) (h hy))

theorem finite_of_perfect_solvable_image {K : Type*} [Group K] [IsSolvable K] (ρ : K →* RationalChange r)
    (hp : derivedSpan (matrixClosure Γ) = lieSpace (rational_matrixClosure Γ))
    (hi : lie (matrixClosure Γ) ⊆ lie (matrixClosure ((⊤ : Subgroup K).map ρ))) :
    (Γ : Set (RationalChange r)).Finite := by
  have hd (n : ℕ) : lie (matrixClosure Γ) ⊆ lie (matrixClosure ((derivedSeries K n).map ρ)) := by
    induction n with
    | zero => exact hi
    | succ n ih => exact lie_le_derived_step ρ n hp ih
  obtain ⟨n, hn⟩ := IsSolvable.solvable (G := K)
  have h := hd n
  rw [hn, Subgroup.map_bot] at h
  have hf : (id '' matrixClosure Γ).Finite := by
    apply (rational_matrixClosure Γ).finite_image_of_exp
    intro A _ X hx
    simp only [lie_bot_eq_zero (h hx), NormedSpace.exp_zero, mul_one]
  rw [image_id] at hf
  have hj : Function.Injective (RationalChange.l : RationalChange r → Mat r) :=
    fun _ _ he => RationalChange.eq_of_left_eq he
  exact (hf.preimage hj.injOn).subset fun _ he => mem_matrixClosure Γ he

theorem finite_of_perfect_virtually_solvable
    (hp : derivedSpan (matrixClosure Γ) = lieSpace (rational_matrixClosure Γ))
    [IsSolvable Δ] (h : Δ ≤ Γ) (hi : Δ.relIndex Γ ≠ 0) : (Γ : Set (RationalChange r)).Finite := by
  apply finite_of_perfect_solvable_image Δ.subtype hp
  have he : (⊤ : Subgroup Δ).map Δ.subtype = Δ := by ext; simp
  rw [he, lie_matrixClosure_eq h hi]

end ZilberPink.Coordinates
