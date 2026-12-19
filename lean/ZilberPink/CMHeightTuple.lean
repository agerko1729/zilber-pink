import ZilberPink.CMHeightJoint
import ZilberPink.CMHeightElliptic
import ZilberPink.EllipticFactorParameters

/-!
# Simultaneous CM tuples, including repetitions and common fields

The individual integral isometries are applied block by block.
The height estimate is for the Hodge tensors of the joint system.
-/

namespace ZilberPink.Legendre

open Coordinates Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {S T : Set X}

theorem CM.HasGradeBound.mono (h : CM.HasGradeBound V S) (hT : T ⊆ S) : CM.HasGradeBound V T := by
  obtain ⟨Q,N,h⟩ := h
  exact ⟨Q,N,fun x hx => h x (hT hx)⟩

theorem CM.hasGradeBound_zero (V : Variation M 0) (S : Set X) : CM.HasGradeBound V S := by
  refine ⟨0,0,fun x _ _ => ?_⟩
  have he : V.Q x = 0 := Matrix.ext fun i => i.elim0
  refine ⟨1,⟨fun i => i.elim0,fun i => i.elim0⟩,?_,?_,?_⟩
  · intro u v
    rw [RationalChange.one_l,Matrix.one_mulVec,Matrix.one_mulVec,he]
  · rw [RationalChange.one_l,one_mul,← he]
    exact V.polarized _ _ (V.covers _)
  exact ⟨1,zero_lt_one,by simp,fun i => i.elim0⟩

theorem CM.hasGradeBound_sum {w : ℤ} (L : List (WeightedVariation M w))
    (h : ∀ U ∈ L, CM.HasGradeBound U.V S) : CM.HasGradeBound (WeightedVariation.sum L).V S := by
  induction L with
  | nil => exact CM.hasGradeBound_zero _ _
  | cons U L ih =>
    have hh := ih (fun V hv => h V (List.mem_cons_of_mem _ hv))
    exact ((h U List.mem_cons_self).directSum hh (U.weight.trans (WeightedVariation.sum L).weight.symm)).mono
      (Set.subset_inter le_rfl le_rfl)

theorem Parameter.HasDiscriminantBound.grade {A : Parameter M} (h : A.HasDiscriminantBound) :
    CM.HasGradeBound A.variation (A.f ⁻¹' exceptional) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨UpperCharts.form,1+k*2,fun x hx he => ?_⟩
  have hp := mem_discIndex hx
  have hs : CM.MarkedGradeCost A.variation UpperCharts.form x (2*(discIndex (A.f x))^2) :=
    CM.exists_marked_grade_bound (CM.primitivePoints_subset _ hp.2)
  apply hs.mono
  rw [pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul (two_le_pointBudget M x) (Nat.pow_le_pow_left (hk x he _ hp) _)

theorem Factors.hasGradeBound_system (A : Fin d → Parameter M) (h : ∀ i, (A i).HasDiscriminantBound) :
    CM.HasGradeBound (system (fun i => (A i).charts)).V {x | ∀ i, (A i).f x ∈ exceptional} := by
  apply CM.hasGradeBound_sum
  intro U hU
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
  exact (h i).grade.mono (fun _ hx => hx i)

variable [IrreducibleSpace X]

theorem Parameter.pair_point_height {A B : Parameter M} (h : A.HasDiscriminantBound) (g : B.HasDiscriminantBound) :
    (A.variation.directSum B.variation rfl).ArithmeticPointHeightBound
      {x | A.f x ∈ exceptional ∧ B.f x ∈ exceptional} :=
  (h.grade.directSum g.grade rfl).point_height

theorem Factors.system_point_height (A : Fin d → Parameter M) (h : ∀ i, (A i).HasDiscriminantBound) :
    (system (fun i => (A i).charts)).V.ArithmeticPointHeightBound {x | ∀ i, (A i).f x ∈ exceptional} :=
  (hasGradeBound_system A h).point_height

end
end ZilberPink.Legendre
