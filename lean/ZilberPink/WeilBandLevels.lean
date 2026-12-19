import ZilberPink.FaceGrowthFunctor
import ZilberPink.WeilBandFaces

/-! # Ray-independence of weights in the interior of every coordinate face -/

namespace ZilberPink.Coordinates.JointCusp

open HodgeMinors WeightEstimate Matrix NormedSpace Set

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    {I : Finset (Fin k)} {m : Fin k → ℕ}

include h hn in
theorem Pencils.weighted_level (hm : ∀ i, i ∈ I ↔ 0 < m i) (D : Chains (face N I)) (E : Chains (generator N (index m)))
    (j : ℤ) : D.level j = E.level j := by
  let n := fun i => if i ∈ I then m i else 1
  have hp (i) : 0 < n i := by unfold n;split <;> first | exact (hm i).mp ‹_› | exact zero_lt_one
  have he : generator (JointCusp.selected N I) (index n) = generator N (index m) := by
    unfold generator
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp [JointCusp.selected,index,n,hi]
    simp [JointCusp.selected,index,hi,Nat.eq_zero_of_not_pos (mt (hm i).mpr hi)]
  have hl := (h.selected I).level_eq (hn.selected I) (m := 1) (fun _ => zero_lt_one) hp
  rw [generator_selected,he] at hl
  exact hl D E j

theorem Logs.action_level (hn : Logs N) (D : Chains (face N I)) (z : Vec k) (j : ℤ) :
    MapsTo (action N z).mulVec (D.level j) (D.level j) := by
  apply D.preserves_level D (action N z).mulVecLin one_ne_zero _ j
  intro v
  change (action N z).mulVec ((face N I).mulVec v) = (1:ℂ) • (face N I).mulVec ((action N z).mulVec v)
  rw [one_smul,mulVec_mulVec,mulVec_mulVec,face,(hn.commutes _ _).eq]

include h hn in
theorem Pencils.lowers_face (D : Chains (face N I)) {i : Fin k} (hi : i ∈ I) (j : ℤ) :
    MapsTo (N i).mulVec (D.level j) (D.level (j-2)) := by
  have hl := (h.selected I).lowers_weight (hn.selected I) (m := 1) (fun _ => zero_lt_one)
  rw [generator_selected] at hl
  intro v hv
  simpa only [JointCusp.selected,if_pos hi] using hl D i j hv

end ZilberPink.Coordinates.JointCusp
