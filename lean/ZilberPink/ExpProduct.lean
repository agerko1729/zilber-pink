import ZilberPink.PeriodRank
import ZilberPink.RealLieArc

/-!
# Differential of a product of two exponentials

At the origin the differential adds the two Lie directions.
At every other point, right translation to the identity sends the
image of the differential into the Lie space.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Filter Module NormedSpace
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem hasFDerivAt_exp_linear (L : E →L[ℂ] Mat r) :
    HasFDerivAt (fun t => exp (L t)) L 0 := by
  have h : HasFDerivAt exp (1 : Mat r →L[ℂ] Mat r) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact h.comp 0 L.hasFDerivAt

theorem tangentMap_exp_linear {d : ℕ} (L : Vec d →L[ℂ] Mat r) :
    tangentMap (fun t => exp (L t)) = L.toLinearMap := by
  apply LinearMap.ext
  intro v
  ext i j
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact DFunLike.congr_fun (p.hasFDerivAt.comp 0 (hasFDerivAt_exp_linear L)).fderiv v

/-- A holomorphic germ in the group has rank at most its Lie dimension. -/
theorem finrank_fderiv_le_lieSpace {F : E → Mat r} {x : E} (ha : AnalyticAt ℂ F x)
    (hm : ∀ᶠ y in 𝓝 x, F y ∈ G) :
    finrank ℂ (fderiv ℂ F x).toLinearMap.range ≤ finrank ℂ (lieSpace hG) := by
  obtain ⟨T, hT, hl, hr⟩ := hG.inverse_mem _ hm.self_of_nhds
  let R := LinearMap.mulRight ℂ (F x)
  have hi : (fderiv ℂ F x).toLinearMap.range ≤ (lieSpace hG).map R := by
    rintro _ ⟨v, rfl⟩
    let q := fun t : ℂ => x + t • v
    have hq : AnalyticAt ℂ q 0 :=
      analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
    have hz : q 0 = x := by simp [q]
    have hd : HasDerivAt q v 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    let f := fun t => F (q t) * T
    have hf : AnalyticAt ℂ f 0 := (ha.comp_of_eq hq hz).fun_mul analyticAt_const
    have hf' : HasDerivAt f ((fderiv ℂ F x v) * T) 0 :=
      (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hz.symm).mul_const T
    have hh : (fderiv ℂ F x v) * T ∈ lieSpace hG := by
      refine ⟨f, by simpa only [f, hz] using hl, ?_, fun i j => ?_⟩
      · have ht : Tendsto q (𝓝 0) (𝓝 x) := by simpa only [hz] using hq.continuousAt.tendsto
        exact (ht.eventually hm).mono fun _ h => hG.mul_mem _ h _ hT
      · let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
        exact ⟨(p.analyticAt _).comp hf, (p.hasFDerivAt.comp_hasDerivAt 0 hf').deriv⟩
    refine ⟨_, hh, ?_⟩
    change fderiv ℂ F x v * T * F x = fderiv ℂ F x v
    rw [mul_assoc, hr, mul_one]
  exact (Submodule.finrank_mono hi).trans (Submodule.finrank_map_le _ _)

/-- Multiply the exponentials of two Lie directions. -/
noncomputable def expProduct (u : (lieSpace hG) × (lieSpace hG)) : Mat r :=
  exp (u.1 : Mat r) * exp (u.2 : Mat r)

@[simp] theorem expProduct_zero : hG.expProduct 0 = 1 := by simp [expProduct]

theorem expProduct_mem (u : (lieSpace hG) × (lieSpace hG)) : hG.expProduct u ∈ G :=
  hG.mul_mem _ (hG.exp_mem u.1.property) _ (hG.exp_mem u.2.property)

private noncomputable def fromLeft : (lieSpace hG) × (lieSpace hG) →L[ℂ] Mat r :=
  (lieSpace hG).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _)

private noncomputable def fromRight : (lieSpace hG) × (lieSpace hG) →L[ℂ] Mat r :=
  (lieSpace hG).subtypeL.comp (ContinuousLinearMap.snd ℂ _ _)

theorem expProduct_analyticAt (u : (lieSpace hG) × (lieSpace hG)) :
    AnalyticAt ℂ hG.expProduct u :=
  ((exp_analytic _).comp (hG.fromLeft.analyticAt u)).fun_mul
    ((exp_analytic _).comp (hG.fromRight.analyticAt u))

theorem expProduct_fderiv_zero (u : (lieSpace hG) × (lieSpace hG)) :
    fderiv ℂ hG.expProduct 0 u = (u.1 : Mat r) + (u.2 : Mat r) := by
  have h := (hasFDerivAt_exp_linear hG.fromLeft).fun_mul'
    (hasFDerivAt_exp_linear hG.fromRight)
  have he := DFunLike.congr_fun h.fderiv u
  change fderiv ℂ hG.expProduct 0 u = exp (hG.fromLeft 0) * (u.2 : Mat r) +
    (u.1 : Mat r) * exp (hG.fromRight 0) at he
  simpa only [map_zero, exp_zero, one_mul, mul_one, add_comm] using he

theorem expProduct_range_zero :
    (fderiv ℂ hG.expProduct 0).toLinearMap.range = lieSpace hG := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change fderiv ℂ hG.expProduct 0 u ∈ lieSpace hG
    rw [hG.expProduct_fderiv_zero]
    exact (lieSpace hG).add_mem u.1.property u.2.property
  · intro T hT
    refine ⟨(⟨T, hT⟩, 0), ?_⟩
    change fderiv ℂ hG.expProduct 0 (⟨T, hT⟩, 0) = T
    simp [hG.expProduct_fderiv_zero]

theorem expProduct_rank_le :
    ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ hG.expProduct y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ hG.expProduct 0).toLinearMap.range := by
  rw [hG.expProduct_range_zero]
  exact .of_forall fun y => hG.finrank_fderiv_le_lieSpace (hG.expProduct_analyticAt y)
    (.of_forall hG.expProduct_mem)

end ZilberPink.Coordinates.RationalGroup
