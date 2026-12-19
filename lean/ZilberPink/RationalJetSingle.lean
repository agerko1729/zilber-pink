import ZilberPink.RationalJetDomain
import ZilberPink.RestrictedJetWeight
import ZilberPink.ABFRank

/-!
# A single finite order test on full components

The degree and the truncation order may vary with each
comparison chart. There is no condition on representatives
for which the low base locus is proper.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


/-- The sum of jet codimensions exceeds the box bound
for one fewer parameter than the generic group dimension. -/
def HasWholeJetTest (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) : Prop :=
  ∃ z, ∃ P : D.Representative I u g y z,
    ∀ᶠ a in (I : Filter ℕ), P.B.Y a = whole X →
      V.data.g (whole X) = 0 ∨ ∃ l s : ℕ, 0 < s ∧
        Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) s + s ^ V.data.g (whole X) <
          s * Module.finrank ℂ (Jets.groupPolynomials (P.jetGroup a) l)

theorem HasJetBounds.wholeJetTest {D : V.ArithmeticPatch L} (hj : D.HasJetBounds I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    D.HasWholeJetTest I u g y := by
  obtain ⟨C,hC⟩ := hj
  let h := V.data.g (whole X)
  rcases h.eq_zero_or_pos with hh | hh
  · obtain ⟨z,P,_⟩ := hC 1 1 zero_lt_one zero_lt_one
    exact ⟨z,P,.of_forall fun _ _ => Or.inl hh⟩
  obtain ⟨l,s,hl,hs',ht⟩ := Jets.exists_rank_test h C
  obtain ⟨z,P,hj⟩ := hC (h*l) s (Nat.mul_pos hh hl) hs'
  refine ⟨z,P,?_⟩
  filter_upwards [hj,P.jetGroup_dimension hs hM hu hy] with a hj hd hY
  obtain ⟨hG,hd⟩ := hd
  rw [hY] at hd
  have hq := Jets.box_le_finrank_groupPolynomials hG l
  dsimp only at hq
  rw [hd] at hq
  right
  refine ⟨h*l,s,hs',lt_of_not_ge fun hn => ?_⟩
  have he := ht (h-1) _ _ hq (by rw [Nat.sub_add_cancel hh]; exact hn) hj
  omega

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
