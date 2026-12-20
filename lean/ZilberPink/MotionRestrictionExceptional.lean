import ZilberPink.MotionRestrictionUniversal
import ZilberPink.MotionNormalizedTest
import ZilberPink.StrataTubeRestrict
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# One exceptional configuration makes the normalized test universal
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function
open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension AffineLine
noncomputable section

open Cardinal in
private theorem independent_pair : ∃ a : Vec 2, AlgebraicIndependent ℚ a := by
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : #ℂ = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
    (by rw [mk_complex]; exact aleph0_lt_continuum)
  have h : #(Fin 2) ≤ #ℂ := mk_le_of_injective
    (show Injective (fun i : Fin 2 => (i.val:ℂ)) from Nat.cast_injective.comp Fin.val_injective)
  obtain ⟨j⟩ := (Cardinal.le_def (Fin 2) t).mp (h.trans_eq hc)
  exact ⟨fun i => (j i).val,ht.1.comp j j.injective⟩

/-- A configuration containing zero, one, and two algebraically independent
numbers is sufficient for the cardinal and transcendence restrictions. -/
theorem residual_cofinal (h : ∃ P : Finset ℂ, AlwaysExceptional P) (Q : Finset ℂ) :
    ∃ R : Finset ℂ, ResidualConfiguration R ∧ ¬ RankBound R 1 ∧ Q ⊆ R := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨a,ha⟩ := independent_pair
  let R : Finset ℂ := {0,1,2} ∪ (Finset.univ.image a ∪ (P ∪ Q))
  have hi : {0,1,2} ⊆ R := Finset.subset_union_left
  have hp : P ⊆ R := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hq : Q ⊆ R := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right
  have ht (i) : a i ∈ R := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  have hn : ¬ RankBound R 1 := fun h => h a ht ha
  have hc : 3 ≤ R.card := by
    have := Finset.card_le_card hi
    rwa [show ({0,1,2}:Finset ℂ).card = 3 by norm_num] at this
  exact ⟨R,⟨hi (by simp),hi (by simp),hc,hP.mono hp,⟨a 0,ht 0,ha.transcendental 0⟩,fun h => (hn h).elim⟩,hn,hq⟩

theorem NormalizedTraceTest.universal (h : NormalizedTraceTest) (he : ∃ P : Finset ℂ, AlwaysExceptional P) :
    ∀ Q : Finset ℂ, ScottMotion.OmissionTest Q := by
  intro Q
  obtain ⟨R,hR,_,hq⟩ := residual_cofinal he Q
  exact (h R hR).restrict hq

theorem universal_of_exceptional (he : ∃ P : Finset ℂ, AlwaysExceptional P) (h : ExceptionalTraceTest) :
    ∀ Q : Finset ℂ, ScottMotion.OmissionTest Q :=
  (exceptionalTraceTest_iff_boundedDegree.mp h).normalized.universal he

theorem exceptionalTraceTest_iff_normalized : ExceptionalTraceTest ↔ NormalizedTraceTest := by
  refine ⟨fun h => (exceptionalTraceTest_iff_boundedDegree.mp h).normalized,fun h => ?_⟩
  exact exceptionalTraceTest_iff_boundedDegree.mpr (fun P he _ _ => h.universal ⟨P,he⟩ P)

theorem exceptionalTraceTest_iff_rank_ge_two : ExceptionalTraceTest ↔
    ∀ P : Finset ℂ, ResidualConfiguration P → ¬ RankBound P 1 → ScottMotion.OmissionTest P := by
  rw [exceptionalTraceTest_iff_normalized]
  refine ⟨fun h P hp _ => h P hp,fun h P hp => ?_⟩
  obtain ⟨R,hR,hr,hq⟩ := residual_cofinal ⟨P,hp.2.2.2.1⟩ P
  exact (h R hR hr).restrict hq

end
end ZilberPink.Coordinates.TubeModel
