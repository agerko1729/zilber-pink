import ZilberPink.RayDegreeOrbit
import ZilberPink.WeilBandLevels

/-!
# Frozen directions of growth are translated positive integral nilpotent rays
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable (I : Finset (Fin k)) (z : Vec k)

def anchor : Vec k := fun i => if i ∈ I then ((z i).re:ℂ) else z i

theorem anchor_height (h : ∀ i, 0 < (z i).im) :
    ∀ i, if i ∈ I then 0 ≤ (anchor I z i).im else 0 < (anchor I z i).im := by
  intro i
  by_cases hi : i ∈ I <;> simp [anchor,hi,h]

theorem anchor_freeze (u : Vec d) :
    JointCusp.freeze I (down (anchor I z)) = (RayDegree.freeze I (arg z u)).1.1 := by
  funext i
  by_cases hi : i ∈ I <;> simp [JointCusp.freeze,RayDegree.freeze,arg,anchor,down,hi]

theorem support (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (i : Fin k) :
    i ∈ I ↔ 0 < cut I m i := by by_cases hi : i ∈ I <;> simp [cut,hi,hm]

theorem translate (u : Vec d) (m : Fin k → ℕ) (n : ℕ) :
    Z (RayDegree.freeze I (arg z u)) (along I (Y z) (fun i => m i) (height n)) =
      anchor I z + vertical n • index (cut I m) := by
  funext i
  by_cases hi : i ∈ I
  · simp [Z,RayDegree.freeze,arg,along,anchor,vertical,index,cut,hi]
    ring
  simp [Z,RayDegree.freeze,arg,along,anchor,index,cut,hi,Y,Complex.re_add_im]

theorem anchor_action {N : Fin k → Mat r} (hn : Logs N) (z : Vec k) (m : Fin k → ℕ) (n : ℕ) :
    action N (z + vertical n • index m) =
      HodgeMinors.phase (generator N (index m)) (vertical n) * action N z := by
  rw [add_comm,action_add hn.commute,action_smul]
end
end ZilberPink.Coordinates.JointCusp.StripOperator
