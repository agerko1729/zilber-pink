import ZilberPink.StrataTubeIndependent
import Mathlib.Analysis.Real.Cardinality

/-!
# Independent sites in a prescribed real interval
-/

namespace ZilberPink.ScottMotion.RealSites

open Set Function Coordinates Cardinal
noncomputable section

theorem exists_independent {a b : ℝ} (h : a < b) (n : ℕ) :
    ∃ x : Vec n, AlgebraicIndependent ℚ x ∧ ∀ i, (x i).im = 0 ∧ (x i).re ∈ Ioo a b := by
  induction n with
  | zero => exact ⟨0,algebraicIndependent_empty_type,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,ht⟩ := ih
    let K := Algebra.adjoin ℚ (range x)
    haveI : Countable (MvPolynomial (Fin n) ℚ) := mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
    haveI : Countable K := hx.aevalEquiv.surjective.countable
    have hc := (Algebraic.countable K ℂ).preimage Complex.ofReal_injective
    obtain ⟨z,hz,he⟩ : ∃ z ∈ Ioo a b, Transcendental K (z:ℂ) := by
      by_contra! hn
      exact h.not_ge (Real.Ioo_countable_iff.mp (hc.mono (fun y hy => not_not.mp (hn y hy))))
    let f := fun i : Option (Fin n) => i.elim (z:ℂ) x
    have hf : AlgebraicIndependent ℚ f := (hx.option_iff_transcendental (z:ℂ)).mpr he
    refine ⟨f ∘ finSuccEquiv n,hf.comp _ (finSuccEquiv n).injective,fun i => ?_⟩
    change (f (finSuccEquiv n i)).im = 0 ∧ (f (finSuccEquiv n i)).re ∈ _
    cases finSuccEquiv n i with
    | none => exact ⟨rfl,hz⟩
    | some j => exact ht j

theorem independent_power {d n : ℕ} {x : Vec d} (h : AlgebraicIndependent ℚ x) (hn : 0 < n) :
    AlgebraicIndependent ℚ (fun i => x i ^ n) := by
  have ht : Transcendental ℚ ((Polynomial.X : Polynomial ℚ)^n) :=
    Polynomial.transcendental _ (by simp [hn.ne']) (by simp)
  simpa only [map_pow,Polynomial.aeval_X] using h.polynomial_aeval_of_transcendental (fun _ => ht)

end
end ZilberPink.ScottMotion.RealSites
