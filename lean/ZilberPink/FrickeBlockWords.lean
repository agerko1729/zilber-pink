import ZilberPink.FrickeSpinWords
import ZilberPink.FrickeCharacters
import ZilberPink.ArithmeticAutomorphism

/-!
# Meridional traces and determinants in small complex representations
-/

namespace ZilberPink.Fuchsian.FrickeBlock

open Coordinates Matrix Set
noncomputable section

variable {G : Type*} [Group G] {r : ℕ} (ρ : G →* Mat r) {a b : G}

theorem determinant_words (ha : IsAlgebraic ℚ (ρ a).det) (hb : IsAlgebraic ℚ (ρ b).det)
    {g : G} (hg : g ∈ Subgroup.closure ({a,b} : Set G)) : IsAlgebraic ℚ (ρ g).det := by
  refine Subgroup.closure_induction (p:=fun i _ => IsAlgebraic ℚ (ρ i).det) ?_ ?_ ?_ ?_ hg
  · rintro i (rfl|rfl)
    · exact ha
    exact hb
  · change IsAlgebraic ℚ (ρ 1).det
    rw [map_one,det_one];exact isAlgebraic_one
  · intro i j _ _ hi hj
    rw [map_mul,det_mul];exact hi.mul hj
  intro i _ hi
  have he : (ρ i⁻¹).det * (ρ i).det = 1 := by rw [← det_mul,← map_mul,inv_mul_cancel,map_one,det_one]
  rw [eq_inv_of_mul_eq_one_left he]
  exact hi.inv

theorem rank_two_words (τ : G →* Mat 2) (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ha : IsAlgebraic ℚ (τ a).trace) (hb : IsAlgebraic ℚ (τ b).trace)
    (hc : IsAlgebraic ℚ (τ (a*b)).trace) (hd : IsAlgebraic ℚ (τ a).det)
    (he : IsAlgebraic ℚ (τ b).det) (g : G) : IsAlgebraic ℚ (τ g).trace := by
  apply algebraic_of_finite_orbit
  apply (finite_singleton (τ g).trace).subset
  rintro _ ⟨σ,rfl⟩
  let τ' := σ.toRingHom.mapMatrix.toMonoidHom.comp τ
  have ht (i : G) : (τ' i).trace = σ (τ i).trace := (AddMonoidHom.map_trace σ.toRingHom _).symm
  have hu (i : G) : (τ' i).det = σ (τ i).det := (σ.toRingHom.map_det _).symm
  exact (ht g).symm.trans (Fricke.equal_of_determinants τ' τ a b
    ((ht a).trans (σ.fix ha)) ((ht b).trans (σ.fix hb)) ((ht (a*b)).trans (σ.fix hc))
    ((hu a).trans (σ.fix hd)) ((hu b).trans (σ.fix he)) hgen g)

theorem algebraic_words (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) (hr : r ≤ 3)
    (ha : IsAlgebraic ℚ (ρ a).trace ∧ IsAlgebraic ℚ (ρ a).det)
    (hb : IsAlgebraic ℚ (ρ b).trace ∧ IsAlgebraic ℚ (ρ b).det)
    (hc : IsAlgebraic ℚ (ρ (a*b)).trace)
    (hu : r = 3 → (ρ a).transpose*ρ a = 1 ∧ (ρ b).transpose*ρ b = 1) (g : G) :
    IsAlgebraic ℚ (ρ g).trace := by
  have hg : g ∈ Subgroup.closure ({a,b} : Set G) := by rw [hgen];trivial
  interval_cases r
  · rw [show (ρ g).trace = 0 by simp [Matrix.trace]];exact isAlgebraic_zero
  · rw [show (ρ g).trace = (ρ g).det by simp [Matrix.trace]]
    exact determinant_words ρ ha.2 hb.2 hg
  · exact rank_two_words ρ hgen ha.1 hb.1 hc ha.2 hb.2 g
  exact FrickeSpin.algebraic_words ρ (FrickeSpin.lift_of_orthogonal (hu rfl).1)
    (FrickeSpin.lift_of_orthogonal (hu rfl).2) ha.1 hb.1 hc hg

end
end ZilberPink.Fuchsian.FrickeBlock
