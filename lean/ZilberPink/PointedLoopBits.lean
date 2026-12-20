import ZilberPink.PointedLoopSets
import ZilberPink.QuadraticSliceReduction

/-!
# The remaining quantitative input is growth of a finite maximum
-/

namespace ZilberPink.Coordinates

open Set Filter AffinePrincipal
noncomputable section

namespace AffineLine

variable (r m : ℕ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
  (F : Mat r) (G : Subgroup (RationalChange r))

private theorem exists_bits (k : ℕ) : ∃ b : ℕ, ∀ j ∈ movingHeights r m a Q F G k, j ≤ 2^b := by
  obtain ⟨c,hc⟩ := (finite_movingHeights r m a Q F G k).bddAbove
  exact ⟨c,fun _ h => (hc h).trans Nat.lt_two_pow_self.le⟩

/-- The least common binary exponent. It is zero if the test family is empty. -/
def movingBits (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_bits r m a Q F G k)

theorem uniformMovingHeight_iff :
    UniformMovingHeight r m a Q F G ↔ Subpower atTop (movingBits r m a Q F G) id := by
  classical
  constructor
  · rintro ⟨H,hH,hh⟩ l
    filter_upwards [hH l,hh] with k hk h
    have hm : movingBits r m a Q F G k ≤ H k := by
      apply Nat.find_min'
      rintro _ ⟨P,h₀,h₁,hc,hp,W,hw,ha,hq,hf,hg,he,rfl⟩
      exact h P h₀ h₁ hc hp W hw ha hq hf hg he
    exact (Nat.pow_le_pow_left hm l).trans hk
  intro h
  refine ⟨_,h,.of_forall ?_⟩
  intro k P h₀ h₁ hc hp W hw x y ha hq hf hg he
  exact Nat.find_spec (exists_bits r m a Q F G k) _ ⟨P,h₀,h₁,hc,hp,W,hw,ha,hq,hf,hg,he,rfl⟩

end AffineLine

theorem rationalPointTest_of_movingBits
    (hh : ∀ r m a Q F G, Subpower atTop (AffineLine.movingBits r m a Q F G) id)
    (hj : ∀ (d : ℕ) (q : RationalPolynomial (d+1)) (hq : q ≠ 0),
      let B := obj (rationalMap (d+1) q) (rationalMap_ne hq)
      ∀ (s : ℕ) (W : Variation B.M s), W ∈ B.movingRepresentatives s →
        ∀ A, Chow.DefinedOverAlgebraics B.M.chow A → W.HasDropJetPatches A ∧ B.MotionEscapeTest W A) :
    RationalPointTest :=
  rationalPointTest_of_plane_heights (fun r m a Q F G =>
    (AffineLine.uniformMovingHeight_iff r m a Q F G).mpr (hh r m a Q F G)) hj

end
end ZilberPink.Coordinates
