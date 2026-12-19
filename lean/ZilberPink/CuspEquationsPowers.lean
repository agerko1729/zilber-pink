import ZilberPink.JointDiskPower
import ZilberPink.JointCuspScale

/-! # Descent of analytic equations through independent power substitutions -/

namespace ZilberPink.Coordinates.JointCusp

open ComplexGerms Filter Set Module
open scoped Topology

noncomputable section

variable {k d : ℕ} {T : Set (Vec k × Vec d)}

private def replaceAt (i : Fin k) (x : ℂ × (Vec k × Vec d)) :=
  (Function.update x.2.1 i x.1,x.2.2)

private def raiseOne (i : Fin k) (m : ℕ) (x : Vec k × Vec d) := replaceAt i (x.1 i ^ m,x)

private theorem descend_one (i : Fin k) (m : ℕ) (hm : 0 < m) (h : ZerosAt (raiseOne i m ⁻¹' T) 0) : ZerosAt T 0 := by
  let E := Vec k × Vec d
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let f : ℂ × E → E := replaceAt i
  have hf : AnalyticAt ℂ f 0 := by
    refine (analyticAt_pi_iff.mpr fun j => ?_).prod (analyticAt_snd.comp analyticAt_snd)
    change AnalyticAt ℂ (fun x : ℂ × E => Function.update x.2.1 i x.1 j) 0
    by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_fst
    simp only [Function.update_of_ne hj]
    exact analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) j
  have hf' : f 0 = 0 := by
    change (Function.update (0:Vec k) i 0,(0:Vec d)) = _
    rw [show (0:ℂ) = (0:Vec k) i from rfl,Function.update_eq_self]
    rfl
  let g := fun x : Vec (finrank ℂ E) => ((e.symm x).1 i,e.symm x)
  have hg : AnalyticAt ℂ g 0 := (analyticAt_pi_iff.mp (analyticAt_fst.comp (e.symm.analyticAt 0)) i).prod (e.symm.analyticAt 0)
  have hg' : g 0 = 0 := by simp [g]
  have hh : ZerosAt (g ⁻¹' (f ⁻¹' T)) 0 := by
    refine (h.preimage hf hf').descend_power hm ?_ hg hg'
    refine Eventually.of_forall fun y => ?_
    change raiseOne i m (f y) ∈ T ↔ f (y.1^m,y.2) ∈ T
    simp [raiseOne,f,replaceAt]
  refine (hh.preimage (e.analyticAt _) (map_zero e)).congr (Eventually.of_forall fun x => ?_)
  change f (g (e x)) ∈ T ↔ x ∈ T
  simp [f,g,replaceAt]

private def raiseSet (m : Fin k → ℕ) (I : Finset (Fin k)) (x : Vec k × Vec d) :=
  (fun i => if i ∈ I then (x.1 i)^m i else x.1 i,x.2)

theorem descend_powers (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (h : ZerosAt ((fun x : Vec k × Vec d => (power m x.1,x.2)) ⁻¹' T) 0) : ZerosAt T 0 := by
  have aux (I : Finset (Fin k)) : ZerosAt (raiseSet m I ⁻¹' T) 0 → ZerosAt T 0 := by
    induction I using Finset.induction with
    | empty =>
      intro h
      exact h.congr (Eventually.of_forall fun x => by simp [raiseSet])
    | @insert i I hi ih =>
      intro h
      apply ih
      apply descend_one i (m i) (hm i)
      refine h.congr (Eventually.of_forall fun x => ?_)
      have he : raiseSet m (insert i I) x = raiseSet m I (raiseOne i (m i) x) := by
        refine Prod.ext ?_ rfl
        funext j
        by_cases hj : j = i <;> simp [raiseSet,raiseOne,replaceAt,hj,hi]
      exact iff_of_eq (congrArg (· ∈ T) he)
  apply aux Finset.univ
  exact h.congr (Eventually.of_forall fun x => by simp [raiseSet];rfl)

end
end ZilberPink.Coordinates.JointCusp
