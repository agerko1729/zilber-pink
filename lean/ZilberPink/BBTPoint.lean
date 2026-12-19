import ZilberPink.AlgebraicZilberPink
import ZilberPink.ABZPowers
import ZilberPink.DomainCurves
import ZilberPink.ChosenPeriodZero

/-!
# Algebraic period factorization and both conclusions in period dimension zero
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ModelObj
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl in
theorem exists_pointFactor (hp : V.data.p (whole X) = 0) :
    ∃ F : V.AlgebraicPeriodFactor hs hΓ origin.M, DenseRange F.f := by
  letI := V.t2Space_domain hs hΓ hl
  letI : Subsingleton origin.M.Points := ⟨fun u v => by
    exact congrArg origin.M.point (Subsingleton.elim (origin.M.value u) (origin.M.value v))⟩
  let b := V.hodgePeriodMap hΓ hs (M.point z)
  let t : origin.X := Classical.choice inferInstance
  let F : V.AlgebraicPeriodFactor hs hΓ origin.M := {
    f := fun _ => t
    regular := M.regular_const origin.M t
    embed := fun _ => b
    closed := continuous_const.isClosedEmbedding (fun _ _ _ => Subsingleton.elim _ _)
    eq_map := fun x => (V.hodgePeriodMap_eq_iff hs hΓ z x).mpr (V.chosenPeriodMap_eq_of_period_zero hΓ hs hp z x)
    germs u := by
      obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl b
      obtain ⟨j,hj⟩ : ∃ j, origin.M.rep u j ≠ 0 := by
        by_contra! hn
        exact origin.M.nonzero u (funext hn)
      exact ⟨j,k,L,fun _ => L.coord b,fun _ => origin.M.chart j u,hj,analyticAt_const,analyticAt_const,
        Eventually.of_forall fun a => ⟨rfl,congrArg (origin.M.chart j) (Subsingleton.elim u _)⟩⟩ }
  exact ⟨F,Surjective.denseRange (fun u => ⟨z,Subsingleton.elim _ u⟩)⟩
end
end ZilberPink.Coordinates.Variation
