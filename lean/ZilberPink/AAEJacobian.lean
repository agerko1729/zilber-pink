import ZilberPink.ZOPrime

/-!
# The differential of a projection in implicit coordinates
-/

namespace ZilberPink.Precision.Locus

open Filter Separation Coordinates MvPolynomial
open scoped Topology
noncomputable section

variable {n m : ℕ} (i : Fin n → Fin m)

def selectMap : Vec m →L[ℂ] Vec n := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i j)

def projectedFields (s : Finset (Fin m)) (p : PolyField m) : Matrix (Fin n) (Fin m) (JetRing m) :=
  fun j k => tangentFields s p k (i j)

private def cut (s : Finset (Fin m)) (v : Vec m) : Vec m := fun k => if k ∈ s then 0 else v k

variable {s : Finset (Fin m)} {p : PolyField m} {x : Vec m} (C : Chart s p x)

private theorem cut_mem (v : Vec m) : cut s v ∈ free s := fun _ hk => if_pos hk

private theorem cut_eq {v : Vec m} (h : v ∈ free s) : cut s v = v := by
  ext k
  by_cases hk : k ∈ s
  · rw [cut,if_pos hk,h k hk]
  exact if_neg hk

private theorem projected_value (y v : Vec m) :
    ((projectedFields i s p).map (eval y)).mulVec v = selectMap i ((atPoint p y).adjugate.mulVec (cut s v)) := by
  ext j
  change (∑ k, eval y (tangentFields s p k (i j)) * v k) = ∑ k, (atPoint p y).adjugate (i j) k * cut s v k
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ s
  · simp [hk,cut,tangentFields]
  rw [cut,if_neg hk,tangentFields,if_neg hk]
  exact congrArg (· * v k) (congrFun (field_value p y k) (i j))

theorem Chart.projected_range :
    ∀ᶠ t in 𝓝 0, (fderiv ℂ (selectMap i ∘ C.c) t).toLinearMap.range =
      ((projectedFields i s p).map (eval (C.c t))).mulVecLin.range := by
  have hd : eval (C.c 0) (jac p).det ≠ 0 := by
    rw [C.center,RingHom.map_det]
    exact C.det
  have hn := ((jac p).det.continuous_eval.continuousAt.comp C.analytic.continuousAt).eventually_ne hd
  filter_upwards [C.jacobian,C.analytic.eventually_analyticAt,hn] with t hJ ha hn
  let A := atPoint p (C.c t)
  have hA : A.det ≠ 0 := by
    change eval (C.c t) (jac p).det ≠ 0 at hn
    rwa [RingHom.map_det] at hn
  rw [fderiv_comp _ (selectMap i).differentiableAt ha.differentiableAt,ContinuousLinearMap.fderiv]
  have he (v) : A.adjugate.mulVec (directions s v) = A.det • fderiv ℂ C.c t v := by
    rw [← hJ,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    let w := A.det⁻¹ • directions s v
    have hw : w ∈ free s := (free s).smul_mem _ ((range_directions _ _).mp ⟨v,rfl⟩)
    refine ⟨w,?_⟩
    change ((projectedFields i s p).map (eval (C.c t))).mulVec w = selectMap i (fderiv ℂ C.c t v)
    rw [projected_value,cut_eq hw,show w = A.det⁻¹ • directions s v from rfl,Matrix.mulVec_smul,
      he,smul_smul,inv_mul_cancel₀ hA,one_smul]
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := (range_directions _ _).mpr (cut_mem (s := s) w)
  refine ⟨A.det • v,?_⟩
  change selectMap i (fderiv ℂ C.c t (A.det • v)) = ((projectedFields i s p).map (eval (C.c t))).mulVec w
  rw [projected_value,← hv,he,map_smul]

end
end ZilberPink.Precision.Locus
