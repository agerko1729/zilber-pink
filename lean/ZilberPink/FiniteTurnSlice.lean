import ZilberPink.CrossingBoundary

/-!
# A punctured polydisk through a face

Keep the nonzero coordinates of a point fixed. On the exponential
cover this slice commutes with shifts in the vanishing coordinates
and contracts the other shifts.
-/

namespace ZilberPink.Coordinates.PuncturedCube

open Set Filter
open scoped Topology

variable {d : ℕ} (p : Vec d)

noncomputable def face (t : Vec d) : Vec d := fun i => if p i = 0 then t i else p i

theorem face_zero : face p 0 = p := by
  ext i
  by_cases h : p i = 0 <;> simp [face,h]

theorem analyticAt_face (t : Vec d) : AnalyticAt ℂ (face p) t := by
  apply analyticAt_pi_iff.mpr
  intro i
  unfold face
  split
  · exact analyticAt_pi_iff.mp analyticAt_id _
  · exact analyticAt_const

variable {p} (hp : ‖p‖ < 1)

include hp in
theorem mapsTo_face : MapsTo (face p) (region d) (region d) := by
  intro t ht i
  by_cases h : p i = 0
  · simpa only [face,if_pos h] using ht i
  rw [face,if_neg h]
  exact ⟨h,(pi_norm_lt_iff zero_lt_one).mp hp i⟩

private noncomputable def faceCoord (p t : Vec d) : Vec d :=
  fun i => if p i = 0 then t i else Complex.log (p i)

private theorem faceCoord_exp (p t : Vec d) : exp (faceCoord p t) = face p (exp t) := by
  ext i
  by_cases h : p i = 0
  · simp only [exp,faceCoord,face,if_pos h]
  simp only [exp,faceCoord,face,if_neg h,Complex.exp_log h]

private theorem continuous_faceCoord (p : Vec d) : Continuous (faceCoord p) := by
  apply continuous_pi
  intro i
  unfold faceCoord
  split
  · exact continuous_apply i
  · exact continuous_const

noncomputable def logFace : C(logRegion d,logRegion d) where
  toFun t := ⟨faceCoord p t.val,exp_mem.mp (by rw [faceCoord_exp]; exact mapsTo_face hp (exp_mem.mpr t.property))⟩
  continuous_toFun := ((continuous_faceCoord p).comp continuous_subtype_val).subtype_mk _

theorem logFace_exp (t : logRegion d) : exp (logFace hp t).val = face p (exp t.val) := faceCoord_exp p t.val

theorem logFace_shift (i : Fin d) (t : logRegion d) :
    logFace hp (shift (Pi.single i 1) t) = shift (if p i = 0 then Pi.single i 1 else 0) (logFace hp t) := by
  apply Subtype.ext
  change faceCoord p (t.val + delta (Pi.single i 1)) =
    faceCoord p t.val + delta (if p i = 0 then Pi.single i 1 else 0)
  ext j
  by_cases hj : j = i
  · subst j
    by_cases hi : p i = 0 <;> simp [faceCoord,delta,hi]
  by_cases hi : p i = 0 <;> simp [faceCoord,delta,hj,hi]

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {g : Vec d → X}

theorem Holomorphic.on_face (h : Holomorphic M g) (hp : ‖p‖ < 1) : Holomorphic M (g ∘ face p) := by
  intro t ht
  let f := fun s => face p (t+s)
  have ha : AnalyticAt ℂ f 0 := (analyticAt_face p _).comp (analyticAt_const.add analyticAt_id)
  exact (h (f 0) (by simpa [f] using mapsTo_face hp ht)).comp_at ha

end ZilberPink.Coordinates.PuncturedCube
