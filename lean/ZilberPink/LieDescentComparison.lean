import ZilberPink.LieDescentUnique
import ZilberPink.LieDescentEquation

/-!
# Arithmetic horizontal Lie isomorphisms on a line

Uniqueness of a horizontal Lie isomorphism forces its
rational coefficients to be arithmetic. Neither a chosen
initial value nor a countability hypothesis is required.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ}

def EquivariantBracket (b : Space P → Vec r → Vec r → Vec r) : Prop :=
  ∀ (σ : ArithmeticAut) x y, coord y = σ (coord x) →
    ∀ u v, b y (σ ∘ u) (σ ∘ v) = σ ∘ b x u v

theorem equivariantBracket_of_coefficients {b : Space P → Vec r → Vec r → Vec r}
    (T : Fin r → ℂ → Mat r) (ht : ∀ k, Equivariant P (T k))
    (he : ∀ x u v k, b x u v k = ∑ i, ∑ j, T k (coord x) i j * u i * v j) : EquivariantBracket b := by
  intro σ x y hy u v
  funext k
  simp only [Function.comp_apply,he,hy,ht k σ _ (coord_notMem x),map_sum,map_mul]
  rfl

theorem bracketMap_conjugate {F : ℂ → Mat r} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    {a b : Space P → Vec r → Vec r → Vec r} (ha : EquivariantBracket a) (hb : EquivariantBracket b)
    (hf : ∀ x, BracketMap (F (coord x)) (a x) (b x)) (σ : ArithmeticAut) (y : Space P) :
    BracketMap (conjugate σ F (coord y)) (a y) (b y) := by
  let x := of (σ.symm (coord y)) (off_arithmetic hp σ.symm (coord_notMem y))
  have hy : coord y = σ (coord x) := (σ.apply_symm_apply _).symm
  have h (w : Vec r) : (conjugate σ F (coord y)).mulVec (σ ∘ w) = σ ∘ (F (coord x)).mulVec w := by
    rw [hy,conjugate_apply]
    exact funext fun i => (σ.toRingHom.map_mulVec (F (coord x)) w i).symm
  have hs : Function.Surjective (fun w : Vec r => σ ∘ w) := fun u =>
    ⟨σ.symm ∘ u,funext fun i => σ.apply_symm_apply (u i)⟩
  intro u v
  obtain ⟨w,rfl⟩ := hs u
  obtain ⟨t,rfl⟩ := hs v
  rw [ha σ x y hy,h,h,h,hb σ x y hy,hf x]

variable {V : Variation (model P) r} {z : Space P} {hs : (model P).Smooth} (D : V.MonodromySplit hs z)
  {A B F : ℂ → Mat D.s} (U : Realization D.moving.variation A) {b : Space P → Vec D.s → Vec D.s → Vec D.s}

theorem arithmetic_of_moving (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (ha : Equivariant P A) (hb : Equivariant P B) (hc : EquivariantBracket (U.bracket (D.E.br ℂ)))
    (hd : EquivariantBracket b) (hF : Horizontal P A B F) (hreg : Regular P F)
    (hi : ∀ t ∉ P, (F t).det ≠ 0) (hf : ∀ x, BracketMap (F (coord x)) (U.bracket (D.E.br ℂ) x) (b x)) :
    ArithmeticRegular P F := by
  apply hreg.arithmetic hp
  intro σ t ht
  have hj (w : ℂ) (hw : w ∉ P) : (conjugate σ F w).det ≠ 0 := by
    rw [conjugate,← RingHom.map_det]
    exact (map_ne_zero σ).mpr (hi _ (off_arithmetic hp σ.symm hw))
  rw [← conjugate_apply]
  exact unique_of_moving D U hF (hF.conjugate_equation hreg hp ha hb σ) hi hj hf
    (bracketMap_conjugate hp hc hd hf σ) _ (off_arithmetic hp σ ht)

theorem arithmetic_of_logarithmic_moving (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (ha : Equivariant P A) (hb : Equivariant P B) (hc : EquivariantBracket (U.bracket (D.E.br ℂ)))
    (hd : EquivariantBracket b) (hA : LogarithmicEnds P A) (hB : LogarithmicEnds P B)
    (hF : Horizontal P A B F) (hi : ∀ t ∉ P, (F t).det ≠ 0)
    (hf : ∀ x, BracketMap (F (coord x)) (U.bracket (D.E.br ℂ) x) (b x)) :
    ArithmeticRegular P F ∧ ArithmeticRegular P (fun z => (F z)⁻¹) := by
  have h := arithmetic_of_moving D U hp ha hb hc hd hF (hF.regular_of_logarithmicEnds hA hB) hi hf
  refine ⟨h,((hF.inverse hi).regular_of_logarithmicEnds hB hA).arithmetic hp ?_⟩
  intro σ t ht
  change (F (σ t))⁻¹ = _
  apply Matrix.inv_eq_right_inv
  rw [h.equivariant hp σ t ht,← map_mul,(F t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hi t ht)),map_one]

end ZilberPink.Fuchsian
