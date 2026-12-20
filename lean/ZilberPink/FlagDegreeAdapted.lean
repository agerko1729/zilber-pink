import ZilberPink.FlagDegreeMinors
import ZilberPink.FlagDegreeColumn
import ZilberPink.FlagDegreeRepair

/-!
# A bounded change to an adapted frame on the affine line

The change is polynomial and invertible at all finite points.
Its entry degrees depend only on the rank and number of
deleted points.
-/

namespace ZilberPink.Coordinates

open Matrix Filter HodgeMinors PlaneVariation Plucker PlaneFlag
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f} (D : (V.planeAtlas hf).Splitting)

namespace FlagDegree

theorem bounded_seed {B : PolMat r} (h : Matches D.frame B) :
    ∃ T : PolMat r, (∀ i j, (T i j).natDegree ≤ flagBound r P.card) ∧
      PlaneFlag.Adapted V.label (Global.H D.frame) T ∧ T.det ≠ 0 := by
  let F : Global V hf := D.frame
  have hc (j : Fin r) : ∃ v : Fin r → Polynomial ℂ, (∀ i, (v i).natDegree ≤ flagBound r P.card) ∧
      (∀ z, (fun i => (v i).eval z) ∈ step V.label (evaluate B z) (V.label j)) ∧
      ∀ i, (v i).eval 0 = evaluate B 0 i j := by
    obtain ⟨k,e,he⟩ := exists_select V.label (V.label j)
    obtain ⟨s,hs⟩ := Function.ne_iff.mp (he.wedge_ne (h.basis 0))
    obtain ⟨u,hu⟩ := vector_center s he 0 hs
    exact ⟨vector B e s u,vector_degree B e s (minor_bound D h he) u,vector_mem s he u,hu⟩
  choose v hd hm he using hc
  let T : PolMat r := fun i j => v j i
  refine ⟨T,fun i j => hd j i,?_,?_⟩
  · filter_upwards [P.eventually_cofinite_notMem] with z hz i j hij
    have hu := hm j z
    rw [h.steps z hz] at hu
    exact (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (F.H_det z)) _ _).mp hu i hij.not_ge
  intro hn
  have heq : evaluate T 0 = evaluate B 0 := Matrix.ext fun i j => he j i
  apply h.basis 0
  rw [← heq,evaluate_det,hn,Polynomial.eval_zero]

theorem bounded_matches : ∃ B : PolMat r, (∀ i j, (B i j).natDegree ≤ flagBound r P.card) ∧
    Matches D.frame B := by
  let F : Global V hf := D.frame
  obtain ⟨B,hb,he⟩ := F.localFrames.exists_frame
  obtain ⟨T,hd,hf',hn⟩ := bounded_seed D ⟨hb,he⟩
  obtain ⟨L,hL,ha,hu⟩ := hf'.correct_bounded hd hn
  exact ⟨L,hL,hu,fun _ hz => F.localFrames.steps ha hu hz⟩

end FlagDegree

theorem PlaneVariation.bounded_adaptation : ∃ B : PolMat r, (∀ i j, (B i j).natDegree ≤ flagBound r P.card) ∧
    ∃ hB : ∀ t, (evaluate B t).det ≠ 0, (Global.reframe D.frame B hB).Adapted := by
  obtain ⟨B,hb,h⟩ := FlagDegree.bounded_matches D
  refine ⟨B,hb,h.basis,fun z hz p => ?_⟩
  have he : (Global.reframe D.frame B h.basis).H z = (evaluate B z)⁻¹ * Global.H D.frame z := by
    change (D.frame.F z * evaluate B z)⁻¹ * _ = _
    rw [Matrix.mul_inv_rev,mul_assoc]
    rfl
  have hs (A T : Mat r) : step V.label (A*T) p = A.mulVec '' step V.label T p := columnSpace_mul ..
  rw [he,hs,← h.steps z hz p,← hs,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.basis z))]

end
end ZilberPink.Coordinates
