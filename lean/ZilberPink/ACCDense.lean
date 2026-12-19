import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.ACCSize

/-!
# Testing the coefficient action on an integral generating set

Density only concerns polynomial equations on the
given matrix image. The conclusion needs no relation
between this image and a Hodge group.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open ShortRows

variable (τ : Γ →* Matrix (Fin r) (Fin r) R)

def DenseMatrices (S : Set Γ) : Prop :=
  ∀ p : MvPolynomial (Fin r × Fin r) R, (∀ g ∈ Submonoid.closure S, eval (coordinates (τ g)) p = 0) →
    ∀ g, eval (coordinates (τ g)) p = 0

def IntegralGenerators (h : ℕ) : Prop :=
  ∃ S : Set Γ, DenseMatrices τ S ∧ ∀ g ∈ S, ∃ B : Matrix (Fin r) (Fin r) ℤ,
    B.map (Int.castRingHom R) = τ g ∧ ∀ i j, (B i j).natAbs ≤ h

theorem denseMatrices_of_alphabet {S : Set Γ} (hs : Submonoid.closure S = ⊤) : DenseMatrices τ S :=
  fun _ h g => h g (by rw [hs]; trivial)

theorem denseMatrices_of_closure {S : Set Γ}
    (hs : ∀ g, τ g ∈ closure (τ '' (Submonoid.closure S : Set Γ))) : DenseMatrices τ S := by
  intro p hp g
  have hc : Continuous (fun T : Matrix (Fin r) (Fin r) R => eval (coordinates T) p) :=
    p.continuous_eval.comp (continuous_pi fun j => (continuous_apply j.2).comp (continuous_apply j.1))
  refine closure_minimal ?_ (isClosed_eq hc continuous_const) (hs g)
  rintro _ ⟨j,hj,rfl⟩
  exact hp j hj

private def actionTest (x : Space (Poly.width r d)) (f : ZVec (Poly.width r d)) : MvPolynomial (Fin r × Fin r) R :=
  ∑ i, C (f i:R) * ∑ j, MvPolynomial.map (Int.castRingHom R) (Poly.universal i j) * C (x j)

private theorem eval_actionTest (x : Space (Poly.width r d)) (f : ZVec (Poly.width r d)) (g : Γ) :
    eval (coordinates (τ g)) (actionTest x f) = test f ((coefficientAction τ d).ρ g x) := by
  change _ = ∑ i, (f i:R) * (coefficientAction τ d).ρ g x i
  simp only [actionTest,map_sum,eval_mul,eval_C,eval_map,Poly.eval_universal,coefficient_apply]

theorem generated_coefficients (r d : ℕ) :
    ∃ b : ℕ, ∀ {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) R) (h : ℕ),
      IntegralGenerators τ h → Generated (coefficientAction τ d) ((Poly.width r d)^2 * (2+h)^b) := by
  obtain ⟨b,hb⟩ := smallMatrix_coefficient r d
  refine ⟨b,?_⟩
  intro Γ _ τ h hg x f hf g
  obtain ⟨S,hd,hs⟩ := hg
  have he : Submonoid.closure S ≤ Submonoid.closure {j | SmallRows (coefficientAction τ d) j ((Poly.width r d)^2 * (2+h)^b)} := by
    apply Submonoid.closure_mono
    intro j hj
    obtain ⟨B,hB,h'⟩ := hs j hj
    exact (hb τ j h B hB h').smallRows
  rw [← eval_actionTest]
  exact hd _ (fun j hj => by rw [eval_actionTest]; exact hf j (he hj)) g

end MatrixRows

end
end ZilberPink.DyadicOrbit
