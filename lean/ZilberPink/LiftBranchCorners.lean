import ZilberPink.PeriodCorner
import ZilberPink.JointCuspDivisor

/-!
# Product coordinates separating the deleted hyperplanes of a polydisk
-/

namespace ZilberPink.Coordinates.ArcResolution

open Function Set Filter Metric JointCusp
open scoped Topology

variable {n : ℕ}

theorem exists_split_box {I : Set (Fin n)} (hI : I.Nonempty) :
    ∃ (k d : ℕ) (c : Vec k × Vec d → Vec n) (r : Vec n → Vec k × Vec d), 0 < k ∧
      (∀ t, AnalyticAt ℂ c t) ∧ (∀ x, AnalyticAt ℂ r x) ∧ c 0 = 0 ∧ r 0 = 0 ∧
      (∀ x, c (r x) = x) ∧ (∀ t, r (c t) = t) ∧
      (∀ t, c t ∈ corners I ↔ divisor t ≠ 0) ∧
      (∀ t, t.1 ∈ PuncturedCube.region k → t.2 ∈ ball 0 1 → c t ∈ box I) := by
  classical
  let J := {i : Fin n // i ∉ I}
  let d := Fintype.card J
  let k := Fintype.card I
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let c := fun (t : Vec k × Vec d) i => if hi : i ∈ I then t.1 (e ⟨i,hi⟩) else t.2 (f ⟨i,hi⟩)
  let r : Vec n → Vec k × Vec d := fun t => (fun i => t (e.symm i).val, fun j => t (f.symm j).val)
  have hr (x) : AnalyticAt ℂ r x :=
    (analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp analyticAt_id _).prod
      (analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp analyticAt_id _)
  have he (t : Vec n) : c (r t) = t := by
    funext i
    by_cases hi : i ∈ I <;> simp [c,hi,r]
  have hf (t : Vec k × Vec d) : r (c t) = t := by
    apply Prod.ext
    · funext i
      obtain ⟨⟨i,hi⟩,rfl⟩ := e.surjective i
      simp [r,c,hi]
    funext i
    obtain ⟨⟨i,hi⟩,rfl⟩ := f.surjective i
    simp [r,c,hi]
  have hc (t) : AnalyticAt ℂ c t := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ I
    · simp only [dif_pos hi]; exact analyticAt_pi_iff.mp analyticAt_fst _
    simp only [dif_neg hi]; exact analyticAt_pi_iff.mp analyticAt_snd _
  have hi (t) : c t ∈ corners I ↔ divisor t ≠ 0 := by
    rw [divisor_ne]
    constructor
    · intro h j
      obtain ⟨⟨i,hi⟩,rfl⟩ := e.surjective j
      simpa only [c,dif_pos hi] using h i hi
    intro h i hi
    simpa only [c,dif_pos hi] using h (e ⟨i,hi⟩)
  have hk : 0 < k := Fintype.card_pos_iff.mpr hI.to_subtype
  refine ⟨k,d,c,r,hk,hc,hr,he 0,rfl,he,hf,hi,fun t ht hx => ?_⟩
  refine ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => ?_),
    (hi t).mpr (divisor_ne.mpr fun i => (ht i).1)⟩
  by_cases h : i ∈ I
  · simpa only [c,dif_pos h] using (ht (e ⟨i,h⟩)).2
  simpa only [c,dif_neg h] using ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hx) (f ⟨i,h⟩))

end ZilberPink.Coordinates.ArcResolution
