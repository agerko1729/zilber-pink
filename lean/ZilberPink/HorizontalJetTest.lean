import ZilberPink.RationalJetSingle

/-!
# One finite order test when the orbit rank drops

The group and the base component may both vary. At an
index where the point rank is at least the component
rank no test is required.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


def HasDropJetTest (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) : Prop :=
  ∃ z, ∃ P : D.Representative I u g y z,
    ∀ᶠ a in (I : Filter ℕ), V.pointOrbitRank (y a) < V.data.a (P.B.Y a) →
      V.data.g (P.B.Y a) = 0 ∨ ∃ l s : ℕ, 0 < s ∧
        Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) s + s ^ V.data.g (P.B.Y a) <
          s * Module.finrank ℂ (Jets.groupPolynomials (P.jetGroup a) l)

/-- Compare the generic orbit ranks of the sampled subvariety
and the arithmetic component. A drop at the individual sample
without a drop between those two ranks requires no order test. -/
def HasRankJetTest (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) (Z : ℕ → Subvariety X) : Prop :=
  ∃ z, ∃ P : D.Representative I u g y z,
    ∀ᶠ a in (I : Filter ℕ), V.data.a (Z a) < V.data.a (P.B.Y a) →
      V.data.g (P.B.Y a) = 0 ∨ ∃ l s : ℕ, 0 < s ∧
        Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) s + s ^ V.data.g (P.B.Y a) <
          s * Module.finrank ℂ (Jets.groupPolynomials (P.jetGroup a) l)

theorem HasDropJetTest.rankTest {D : V.ArithmeticPatch L} (hj : D.HasDropJetTest I u g y)
    {Z : ℕ → Subvariety X} (hb : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) :
    D.HasRankJetTest I u g y Z := by
  obtain ⟨z,P,hP⟩ := hj
  refine ⟨z,P,?_⟩
  filter_upwards [hP,hb] with a hP hb h
  exact hP (((V.domain_isGreatest (Z a)).2 ⟨y a,hb,rfl⟩).trans_lt h)

theorem HasJetBounds.dropJetTest {D : V.ArithmeticPatch L} (hj : D.HasJetBounds I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    D.HasDropJetTest I u g y := by
  obtain ⟨C,hC⟩ := hj
  obtain ⟨z,P,_⟩ := hC 1 1 zero_lt_one zero_lt_one
  obtain ⟨h,hd⟩ := P.exists_constant_dimension hs hM hu hy
  rcases h.eq_zero_or_pos with rfl | hh
  · exact ⟨z,P,hd.mono fun _ h _ => Or.inl h⟩
  obtain ⟨l,s,hl,hs',ht⟩ := Jets.exists_rank_test h C
  obtain ⟨w,Q,hj⟩ := hC (h*l) s (Nat.mul_pos hh hl) hs'
  refine ⟨w,Q,?_⟩
  filter_upwards [hj,Q.jetGroup_dimension hs hM hu hy,hd,Q.component_eq P hM hu hy] with a hj hdim hd he _
  obtain ⟨hG,hdim⟩ := hdim
  rw [he,hd] at hdim ⊢
  have hq := Jets.box_le_finrank_groupPolynomials hG l
  dsimp only at hq
  rw [hdim] at hq
  right
  refine ⟨h*l,s,hs',lt_of_not_ge fun hn => ?_⟩
  have he := ht (h-1) _ _ hq (by rw [Nat.sub_add_cancel hh]; exact hn) hj
  omega

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
