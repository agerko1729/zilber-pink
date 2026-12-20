import ZilberPink.MixedWordsTriple
import ZilberPink.MixedWordsSpectrum
import ZilberPink.MixedWordsIndex

/-!
# Two traces of the commutator for an action on a pair of three-dimensional blocks
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix Set
noncomputable section

variable {G : Type*} [Group G] {r : ℕ} {ρ : G →* Mat r} {a b : G}

structure Side (S : Subgroup G) where
  M : G → Mat 3
  one : M 1 = 1
  mul : ∀ x ∈ S, ∀ y ∈ S, M (x*y) = M x * M y
  orth : ∀ x ∈ S, (M x).transpose*(M x) = 1

structure PairAction (ρ : G →* Mat r) where
  S : Subgroup G
  even : ∀ x ∉ S, ∀ y ∉ S, x*y ∈ S
  L : Side S
  R : Side S
  trace : ∀ x ∈ S, (ρ x).trace = (L.M x).trace+(R.M x).trace
  odd : ∀ x ∉ S, (ρ x).trace = 0

namespace PairAction

variable (D : PairAction ρ)

theorem split {x : G} (hx : x ∈ D.S) (h : Known ρ x) :
    IsAlgebraic ℚ (D.L.M x).trace ∧ IsAlgebraic ℚ (D.R.M x).trace := by
  obtain ⟨hu,hv⟩ := h
  rw [D.trace x hx] at hu
  rw [D.trace _ (D.S.mul_mem hx hx),D.L.mul x hx x hx,D.R.mul x hx x hx] at hv
  exact split_trace (D.L.orth _ hx) (D.R.orth _ hx) hu hv

theorem swapping (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) (ha : a ∉ D.S) (hb : b ∉ D.S)
    (hu : Known ρ (U a)) (hv : Known ρ (b*b)) (hw : Known ρ (B a b))
    (hc : Known ρ (circuit a b)) (g : G) : IsAlgebraic ℚ (ρ g).trace := by
  have h₁ : U a ∈ D.S := D.S.inv_mem (D.even a ha a ha)
  have h₂ : B a b ∈ D.S := D.even a ha b hb
  have h₃ : C a b ∈ D.S := by
    rw [show C a b = a*a*(b*a⁻¹) by unfold C;group]
    exact D.S.mul_mem (D.even a ha a ha) (D.even b hb a⁻¹ fun h => ha (D.S.inv_mem_iff.mp h))
  have he := evenPart_le h₁ h₂ h₃
  by_cases hg : g ∈ D.S
  swap
  · rw [D.odd _ hg];exact isAlgebraic_zero
  have hi := (even_or_translate hgen g).resolve_right (fun h => ha (by
    have k := D.S.mul_mem (he h) (D.S.inv_mem hg)
    rwa [mul_inv_cancel_right] at k))
  have ht (F : Side D.S) (hF : ∀ x ∈ D.S, Known ρ x → IsAlgebraic ℚ (F.M x).trace) :
      IsAlgebraic ℚ (F.M g).trace := by
    refine triple_words F.M F.one F.mul h₁ h₃ h₂ F.orth
      (hF _ h₁ hu) (hF _ h₃ (hw.conj a)) (hF _ h₂ hw) ?_ ?_ ?_ hi
    · rw [show U a*C a b*B a b = b*b by unfold U C B;group]
      exact hF _ (D.even b hb b hb) hv
    · refine hF _ (D.S.mul_mem h₃ (D.S.inv_mem h₂)) ?_
      rw [show C a b*(B a b)⁻¹ = a*circuit a b*a⁻¹ by unfold C B circuit;group]
      exact hc.conj a
    refine hF _ (D.S.mul_mem (D.S.mul_mem (D.S.mul_mem h₂ h₁) (D.S.inv_mem h₃)) (D.S.inv_mem h₁)) ?_
    rw [show B a b*U a*(C a b)⁻¹*(U a)⁻¹ = circuit a b by unfold C B U circuit;group]
    exact hc
  rw [D.trace g hg]
  exact (ht _ fun _ h k => (D.split h k).1).add (ht _ fun _ h k => (D.split h k).2)

theorem fixed (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) (ha : a ∈ D.S) (hb : b ∈ D.S)
    (hu : Known ρ a) (hv : Known ρ b) (hw : Known ρ (a*b)) (g : G) : IsAlgebraic ℚ (ρ g).trace := by
  have he : ∀ x, x ∈ D.S := by
    have hf : Subgroup.closure ({a,b} : Set G) ≤ D.S :=
      (Subgroup.closure_le _).mpr (by rintro _ (rfl|rfl) <;> assumption)
    exact fun x => hf (by rw [hgen];trivial)
  have ht (F : Side D.S) (hF : ∀ x, Known ρ x → IsAlgebraic ℚ (F.M x).trace) :
      IsAlgebraic ℚ (F.M g).trace := by
    let τ : G →* Mat 3 := {toFun := F.M, map_one' := F.one, map_mul' := fun x y => F.mul x (he x) y (he y)}
    exact FrickeSpin.algebraic_words τ (FrickeSpin.lift_of_orthogonal (F.orth a ha))
      (FrickeSpin.lift_of_orthogonal (F.orth b hb)) (hF _ hu) (hF _ hv) (hF _ hw) (by rw [hgen];trivial)
  rw [D.trace g (he g)]
  exact (ht _ fun _ h => (D.split (he _) h).1).add (ht _ fun _ h => (D.split (he _) h).2)

end PairAction
end
end ZilberPink.Fuchsian.MixedWords
