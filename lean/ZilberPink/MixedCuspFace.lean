import ZilberPink.FaceGrowthPencil
import ZilberPink.MixedCuspLimit

/-!
# Limiting Hodge structures on the individual faces

Fix the inactive coordinates at height one. The omitted
logarithms become zero, and the full sum of the remaining
ones is exactly the original face sum.
-/

namespace ZilberPink.Coordinates.JointCusp

open Set Matrix NormedSpace WeightEstimate

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

noncomputable def selected (N : Fin k → Mat r) (I : Finset (Fin k)) : Fin k → Mat r :=
  fun i => if i ∈ I then N i else 0

theorem Logs.selected (hn : Logs N) (I : Finset (Fin k)) : Logs (JointCusp.selected N I) := by
  refine ⟨fun i => ?_,fun i σ => ?_,fun i j => ?_⟩
  · by_cases hi : i ∈ I <;> simp [JointCusp.selected,hi,hn.nilp]
  · by_cases hi : i ∈ I <;> simp [JointCusp.selected,hi,hn.rational]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [JointCusp.selected,hi,hj,hn.commute]

theorem generator_selected (I : Finset (Fin k)) : generator (selected N I) (index 1) = face N I := by
  unfold face generator
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I <;> simp [selected,faceIndex,index,hj]

theorem face_selected {I J : Finset (Fin k)} (hi : I ⊆ J) : face (selected N J) I = face N I := by
  unfold face generator
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I
  · rw [selected,if_pos (hi h)]
  simp [faceIndex,index,h]

noncomputable def fixOutside (I : Finset (Fin k)) (z : Vec k) := fun i => if i ∈ I then z i else Complex.I

theorem Pencils.selected (h : Pencils w a Q H (fun i => exp (N i))) (I : Finset (Fin k)) :
    Pencils w a Q (fun x => H (fixOutside I x.1,x.2)) (fun i => exp (JointCusp.selected N I i)) := by
  let f := fun x : Vec k × Vec d => (fixOutside I x.1,x.2)
  have ha (x) : AnalyticAt ℂ f x := by
    refine (analyticAt_pi_iff.mpr fun i => ?_).prod analyticAt_snd
    by_cases hi : i ∈ I
    · simp only [fixOutside,hi,if_pos];exact analyticAt_pi_iff.mp analyticAt_fst i
    simp only [fixOutside,hi,if_false];exact analyticAt_const
  have hh (x) (hx : x ∈ region k d) : f x ∈ region k d :=
    ⟨fun i => by by_cases hi : i ∈ I <;> simp [f,fixOutside,hi,hx.1 i],hx.2⟩
  refine ⟨fun x hx => (h.marked _ (hh x hx)).comp (ha x),?_,?_,?_⟩
  · intro x hx i
    change H (fixOutside I (x.1+Pi.single i 1),x.2) = exp (JointCusp.selected N I i) * H (f x)
    by_cases hi : i ∈ I
    · have he : fixOutside I (x.1+Pi.single i 1) = fixOutside I x.1 + Pi.single i 1 := by
        ext j;by_cases hj : j = i <;> simp [fixOutside,hj,hi]
      rw [he,JointCusp.selected,if_pos hi]
      exact h.shift (f x) (hh x hx) i
    have he : fixOutside I (x.1+Pi.single i 1) = fixOutside I x.1 := by
      ext j;by_cases hj : j = i <;> simp [fixOutside,hj,hi]
    rw [he,JointCusp.selected,if_neg hi,exp_zero,one_mul]
  · intro i
    by_cases hi : i ∈ I
    · simpa [JointCusp.selected,hi] using h.real i
    simp [JointCusp.selected,hi]
  intro i u v
  by_cases hi : i ∈ I
  · simpa [JointCusp.selected,hi] using h.isometry i u v
  simp [JointCusp.selected,hi]

theorem Pencils.exists_face_grading (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hk : 0 < k)
    (I : Finset (Fin k)) (D : Chains (face N I)) :
    ∃ B, Grading D w a B (JointCusp.selected N I) := by
  have hg := h.selected I
  have hs := hn.selected I
  obtain ⟨F,hF⟩ := hg.exists_unwinds hs hk
  have ht := hg.grading hs hF (m := 1) (fun _ => zero_lt_one)
  rw [generator_selected] at ht
  exact ⟨_,ht D⟩

end ZilberPink.Coordinates.JointCusp
