import ZilberPink.AZAdjoint
import ZilberPink.CurveSemidirectOrbit
import ZilberPink.AMTheorem
import ZilberPink.AAIPi

/-!
# Equal moving characters give a conjugator preserving the Lie bracket
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic CurveAction
noncomputable section

private def traceKeepers {G K : Type} [Group G] (χ : G → K) : Subgroup (MulAut G) where
  carrier := {e | ∀ g, χ (e g) = χ g}
  one_mem' := fun _ => rfl
  mul_mem' ha hb := fun g => (ha _).trans (hb g)
  inv_mem' {a} ha := fun g => by simpa using (ha (a.symm g)).symm

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem exists_moving_conjugator (e : MulAut (M.LoopCompletion z))
    (he : ∀ g, matrixTrace (D.moving.variation.dyadicPi z) (e g) =
      matrixTrace (D.moving.variation.dyadicPi z) g) :
    ∃ P : Square ℚ_[2] D.s, IsUnit P ∧ D.E.PreservesBracket P ∧
      ∀ g, P * D.moving.variation.dyadicPi z g = D.moving.variation.dyadicPi z (e g) * P := by
  let W := D.moving.variation
  let ρ := W.dyadicPi z
  let J := traceKeepers (matrixTrace ρ)
  let α := J.subtype
  let σ := geometricRep α ρ
  obtain ⟨R,hR⟩ := W.exists_integral_monodromy_matrices z
  have hr : range σ = closure (range fun j => (R j).map (Int.castRingHom ℚ_[2])) := by
    change range (W.dyadicPi z ∘ leftEquiv α) = _
    rw [range_comp,(leftEquiv α).surjective.range_eq,image_univ,dyadicPi,Trace.range_dyadic,
      W.integerPi_cast_range _ ℚ_[2] R hR]
  have hi (a : Total α) (b : kernel α) :
      (σ (conj (kernel α) a b)).trace = (σ b).trace :=
    (conjugate_trace α ρ a b).trans (a.right.property _)
  obtain ⟨B⟩ := W.exists_monodromySplit_smooth hs z
  let F := B.movingData_dense R hR σ (subset_closure.trans hr.symm.subset) hr.subset hi
  let A := D.extendAdjoint B F (fun a x => D.adjoint_closure R hR (hr.subset (mem_range_self a)) x)
  let a : Total α := SemidirectProduct.inr (⟨e,he⟩ : J)
  refine ⟨A.matrixAction a,(Group.isUnit a).map A.matrixAction,A.matrixAction_preserves a,fun g => ?_⟩
  have h (u : M.LoopCompletion z) : A.matrixAction (SemidirectProduct.inl u) = ρ u :=
    A.matrixAction_restricts ((leftEquiv α).symm u)
  have hm : a * SemidirectProduct.inl g = SemidirectProduct.inl (e g) * a := by
    change SemidirectProduct.inr (⟨e,he⟩ : J) * SemidirectProduct.inl g =
      SemidirectProduct.inl (α (⟨e,he⟩ : J) g) * SemidirectProduct.inr (⟨e,he⟩ : J)
    rw [SemidirectProduct.inl_aut,map_inv,inv_mul_cancel_right]
  change A.matrixAction a * ρ g = ρ (e g) * A.matrixAction a
  rw [← h g,← h (e g),← map_mul,← map_mul,hm]

end
end ZilberPink.Coordinates.Variation.MonodromySplit
