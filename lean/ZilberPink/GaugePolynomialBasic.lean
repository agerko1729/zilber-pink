import ZilberPink.GaugeBoundedDescent

/-!
# Polynomial connection and bracket matrices after clearing the punctures
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open PlaneFlag
variable {Q R : PolMat r} {b d : ℕ} {z : ℂ}

abbrev Numerators (r : ℕ) := Option (Fin r) → PolMat r

def Numerator (P : Finset ℂ) (A : Data r) (N : Numerators r) :=
  ∀ k t, t ∉ P → evaluate (N k) t = poles P t • A k t

def BoundedBy (N : Numerators r) (d : ℕ) := ∀ i, DegreeLE (N i) d

def mapPol (σ : ArithmeticAut) (Q : PolMat r) : PolMat r := fun i j => (Q i j).map σ.toRingHom

theorem map_degree (σ : ArithmeticAut) (h : DegreeLE Q b) : DegreeLE (mapPol σ Q) b := by
  intro i j
  rw [mapPol,Polynomial.natDegree_map]
  exact h i j

theorem eval_mapPol (σ : ArithmeticAut) (Q : PolMat r) :
    evaluate (mapPol σ Q) = conjugate σ (evaluate Q) := by
  funext z
  obtain ⟨t,rfl⟩ := σ.surjective z
  rw [conjugate_apply]
  ext i j
  exact Polynomial.eval_map_apply σ.toRingHom t

theorem regular_polynomial (Q : PolMat r) : Regular P (evaluate Q) := by
  refine ⟨0,Q,fun _ _ _ _ => ?_⟩
  rw [pow_zero,div_one]
  rfl

theorem Numerator.acted {N : Numerators r} (h : Numerator P A N) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) : Numerator P (act A σ) (mapPol σ ∘ N) := by
  intro i z hz
  obtain ⟨t,rfl⟩ := σ.surjective z
  have ht : t ∉ P := by simpa using off_arithmetic hp σ.symm hz
  rw [comp_apply,eval_mapPol,act,conjugate_apply,conjugate_apply,h i t ht,← arithmetic_poles hp]
  ext j k
  exact map_mul σ _ _

theorem polynomial_ext (hQ : DegreeLE Q b) (hR : DegreeLE R b) {S : Finset ℂ}
    (hS : b < S.card) (he : ∀ t ∈ S, evaluate Q t = evaluate R t) : Q = R := by
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective (p := fun t => t ∈ S))
  · intro t
    change evaluate (Q-R) t.val i j = 0
    rw [evaluate_sub,he _ t.property,sub_self]
    rfl
  exact lt_of_le_of_lt (hQ.sub hR i j) (by simpa using hS)

end FilteredLine
end
end ZilberPink.Fuchsian
