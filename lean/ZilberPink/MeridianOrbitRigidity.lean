import ZilberPink.MeridianOrbitCircuit
import ZilberPink.AdjointMeridianLie

/-! A compact action permuting peripheral classes has finite orbit under the Lie rank test. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates GroupRigidity
variable {A B : Type} [TopologicalSpace A] [IrreducibleSpace A] {m n : ℕ} {M : ProjectiveModel A m}
    {V : Variation M r} {hs : M.Smooth} {z : A} (D : V.MonodromySplit hs z)
    {u : Fin n → M.Loops z} (c : Scott.Circuit u)
    (hr : ∑ j, lieCodim V z (V.piMatrices (M.point z) (u j)) ≤ 2 * V.monodromyDimension z)
    (hl : ∀ j, ∃ k : ℕ, 0 < k ∧ (D.moving.variation.dyadicPi z (eta _ (u j)) ^ k - 1)^D.s = 0)

include c hr hl in
theorem arithmetic_readings (f : ℚ_[2] →+* ℂ) (α : MulAut (M.LoopCompletion z))
    (ha : Continuous α) (he : Reorders α (eta _ ∘ u)) (w : M.Loops z) :
    IsAlgebraic ℚ (f (matrixTrace (D.moving.variation.dyadicPi z) (α (eta _ w)))) := by
  let W := D.moving.variation
  obtain ⟨e,h⟩ := he
  have hh (j) : ((W.dyadicPi z (α (eta _ (u j)))).map f - 1).rank ≤
      lieCodim V z (V.piMatrices (M.point z) (u (e j))) := by
    rw [lieCodim_piMatrices D,← W.map_dyadicPi_eta z f]
    obtain ⟨g,hg⟩ := h j
    apply rank_of_closure f (W.dyadicPi z) (dyadic_continuous _)
    exact subset_closure ⟨1,g,by simpa only [pow_one,comp_apply] using hg⟩
  apply algebraic_trace_dyadic D α ha f c ?_ ?_ w
  · calc
      _ ≤ ∑ j, lieCodim V z (V.piMatrices (M.point z) (u (e j))) := Finset.sum_le_sum fun j _ => hh j
      _ = ∑ j, lieCodim V z (V.piMatrices (M.point z) (u j)) :=
        Equiv.sum_comp e (fun j => lieCodim V z (V.piMatrices (M.point z) (u j)))
      _ ≤ _ := by rwa [D.rank_eq]
  intro j
  obtain ⟨g,hg⟩ := h j
  obtain ⟨k,hk,hu⟩ := hl (e j)
  refine ⟨k,hk,?_⟩
  simp only [comp_apply] at hg
  rw [hg]
  exact Scott.conjugation (W.dyadicPi z) _ g hu

variable [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]

include c hr hl in
theorem finite_of_rigidity (α : B →* MulAut (M.LoopCompletion z))
    (ha : Continuous (fun p : B × M.LoopCompletion z => α p.1 p.2))
    (he : ∀ g, Reorders (α g) (eta _ ∘ u)) :
    (traceOrbit α (matrixTrace (V.dyadicPi z))).Finite := by
  have hb (b : B) : Continuous (α b) := ha.comp (f := fun y => (b,y)) (continuous_const.prodMk continuous_id)
  have hy (y : M.LoopCompletion z) : Continuous (fun b => α b y) :=
    ha.comp (f := fun b => (b,y)) (continuous_id.prodMk continuous_const)
  apply (D.finite_dyadic_moving_iff hb).mp
  apply finite_dyadic_of_countable D.moving.variation hs α hb hy
  obtain ⟨f⟩ := padic_complex_embedding 2
  have hc : {y : ℂ | IsAlgebraic ℚ y}.Countable := by
    refine (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono fun y h => ?_
    exact mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr h)
  intro w
  refine (hc.preimage f.injective).mono ?_
  rintro _ ⟨b,rfl⟩
  exact arithmetic_readings D c hr hl f _ (hb b) (he b) w

end
end ZilberPink.MeridianOrbit
