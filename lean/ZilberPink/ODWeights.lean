import ZilberPink.ODFrame
import ZilberPink.ODSeparation

/-!
# From the two scalar tests to simultaneous descent

Existence of the indicated flag and the size comparisons
for that flag are hypotheses. The two tests use the exact
images at the indicated scalars, including at a rank drop.
-/

namespace ZilberPink.OrbitDescent

open FlagRank

variable {ι α β : Type}

def WedgeComparison (x : Copies ι α β) : Prop :=
  ∀ (l : ℕ) (p q : Fin l → β × Equiv.Perm α) (a : ℂ),
    wedge (permuted x) p ≠ 0 → wedge (permuted x) q = a • wedge (permuted x) p →
    ∃ (m : ℕ) (e : Fin m ≃ (Fin l → α → ι)) (D : PairSteps m) (s : ℕ) (L : ℤ),
      Antitone D ∧ D 0 = ⊤ ∧
      D s = Submodule.span ℂ {(wedge (permuted x) p ∘ e, wedge (permuted x) q ∘ e)} ∧
      D (s + 1) = ⊥ ∧ (¬ IsAlgebraic ℚ a → ∀ n : ℕ,
        SizeAgreement (gradedWeight L (s + 1) (imageSteps D a))
          (gradedWeight L (s + 1) (imageSteps D ((n : ℂ) - a))))

theorem WedgeComparison.ratios {x : Copies ι α β} (h : WedgeComparison x) :
    AlgebraicRatios x := by
  intro l p q a hp he
  obtain ⟨m, e, D, s, L, hd, hb, ht, hf, hc⟩ := h l p q a hp he
  let v := wedge (permuted x) p ∘ e
  have hv : v ≠ 0 := by
    intro hh
    apply hp
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun hh j
  rw [he] at ht
  exact algebraic_of_image_comparison D s L v hv a hd hb ht hf
    fun ha n => (sizeAgreement_iff _ _).mp (hc ha n)

variable {J : Type} [Fintype ι] [DecidableEq ι] {μ ν : J → Type}
    [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)] [∀ j, Fintype (ν j)]
    (U : ∀ j, Copies ι (μ j) (ν j))

theorem algebraic_frame_of_comparison (hu : ∀ j, U j ≠ 0)
    (h : ∀ (s : Finset J) (m : ℕ), WedgeComparison (repeated m (joined (fun j : s => U j)))) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j, AlgebraicLine (act A (U j)) :=
  exists_algebraic_frame U hu fun s m => (h s m).ratios

end ZilberPink.OrbitDescent
