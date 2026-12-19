import ZilberPink.LieDescentComparison

/-!
# Comparing moving realizations in arithmetic frames

The equality of loop traces gives a filtered Lie
isomorphism. If the two connection and bracket matrices
are arithmetic in the supplied frames and the connections have
logarithmic ends, both comparison matrices are regular over the algebraic
numbers. The filtrations need no arithmeticity assumption.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {z : Space P} {hs : (model P).Smooth} (D : V.MonodromySplit hs z) (E : W.MonodromySplit hs z)
    {A : ℂ → Mat D.s} {B : ℂ → Mat E.s}

private theorem arithmetic_of_pair {k : ℕ} (C : Realization D.moving.variation A) {T : ℂ → Mat k}
    {b : Space P → Vec k → Vec k → Vec k} {F : ℂ → Matrix (Fin k) (Fin D.s) ℂ}
    {G : ℂ → Matrix (Fin D.s) (Fin k) ℂ} (hk : k = D.s)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : Equivariant P A) (hb : Equivariant P T)
    (hc : EquivariantBracket (C.bracket (D.E.br ℂ))) (hd : EquivariantBracket b)
    (hA : LogarithmicEnds P A) (hT : LogarithmicEnds P T) (hF : Horizontal P A T F)
    (hi : ∀ x : Space P, G (coord x) * F (coord x) = 1)
    (hf : ∀ (x : Space P) u v, (F (coord x)).mulVec (C.bracket (D.E.br ℂ) x u v) =
      b x ((F (coord x)).mulVec u) ((F (coord x)).mulVec v)) :
    ArithmeticRegular P F ∧ ArithmeticRegular P G := by
  subst k
  have he (t) (ht : t ∉ P) : G t * F t = 1 := hi (of t ht)
  have hn (t) (ht : t ∉ P) : (F t).det ≠ 0 := by
    intro h
    have h' := congrArg Matrix.det (he t ht)
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at h'
    exact zero_ne_one h'
  obtain ⟨h₁,N,q,hq,h₂⟩ := arithmetic_of_logarithmic_moving D C hp ha hb hc hd hA hT hF hn hf
  refine ⟨h₁,N,q,hq,fun t ht i j => ?_⟩
  rw [← Matrix.inv_eq_left_inv (he t ht)]
  exact h₂ t ht i j

theorem exists_arithmetic_filtered_lie_iso (C : Realization D.moving.variation A)
    (L : Realization E.moving.variation B) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (ha : Equivariant P A) (hb : Equivariant P B) (hc : EquivariantBracket (C.bracket (D.E.br ℂ)))
    (hd : EquivariantBracket (L.bracket (E.E.br ℂ))) (hA : LogarithmicEnds P A) (hB : LogarithmicEnds P B)
    (h : D.movingCharacter = E.movingCharacter) :
    ∃ (f : ℂ → Matrix (Fin E.s) (Fin D.s) ℂ) (g : ℂ → Matrix (Fin D.s) (Fin E.s) ℂ),
      Horizontal P A B f ∧ Horizontal P B A g ∧ ArithmeticRegular P f ∧ ArithmeticRegular P g ∧
      ∀ x : Space P, g (coord x) * f (coord x) = 1 ∧ f (coord x) * g (coord x) = 1 ∧
        (∀ p, (f (coord x)).mulVec '' C.filtration x p = L.filtration x p) ∧
        ∀ u v, (f (coord x)).mulVec (C.bracket (D.E.br ℂ) x u v) =
          L.bracket (E.E.br ℂ) x ((f (coord x)).mulVec u) ((f (coord x)).mulVec v) := by
  obtain ⟨f,g,hf,hg,_,_,he⟩ := exists_regular_filtered_lie_iso D E C L hA hB h
  have hk : E.s = D.s := by
    obtain ⟨F,_,_⟩ := D.comparison_of_movingCharacter E h
    simpa using (F z).finrank_eq.symm
  obtain ⟨hu,hv⟩ := arithmetic_of_pair D C hk hp ha hb hc hd hA hB hf (G := g)
    (fun x => (he x).1) (fun x => (he x).2.2.2)
  exact ⟨f,g,hf,hg,hu,hv,he⟩

end ZilberPink.Fuchsian
