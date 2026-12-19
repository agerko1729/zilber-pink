import ZilberPink.JointCuspAction
import ZilberPink.JointCuspPencils

/-! # Independence of all logarithmic branches -/

namespace ZilberPink.Coordinates.JointCusp

open Set Filter NormedSpace HodgeMinors HalfplaneProduct
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

theorem agree_periodic {Y : Type} {F : Vec k → Y}
    (h : ∀ x ∈ upper k, ∀ i, F (x + Pi.single i 1) = F x)
    {z t : Vec k} (hz : z ∈ upper k) (ht : t ∈ upper k) (he : down z = down t) : F z = F t := by
  have ha (S : Finset (Fin k)) : ∃ x ∈ upper k, F z = F x ∧
      (∀ i ∈ S, x i = t i) ∧ (∀ i ∉ S, x i = z i) := by
    induction S using Finset.induction with
    | empty => exact ⟨z,hz,rfl,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨x,hx,hF,hxt,hxz⟩ := ih
      have hp : ∀ u : ℂ, 0 < u.im → (F ∘ Function.update x i) (u+1) = (F ∘ Function.update x i) u := by
        intro u hu
        rw [Function.comp_apply,Function.comp_apply,update_shift]
        exact h _ (update_upper hx i hu) i
      have hh := WeightEstimate.periodic_upper hp (hz i) (congrFun he i)
      rw [← hxz i hi,Function.comp_apply,Function.update_eq_self] at hh
      refine ⟨_,update_upper hx i (ht i),hF.trans hh,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [Function.update_self]
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),hxt j hj]
      intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1,hxz j hj.2]
  obtain ⟨x,_,hx,he,_⟩ := ha Finset.univ
  exact hx.trans (congrArg F (funext fun i => he i (Finset.mem_univ _)))

theorem Pencils.agree (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    {z t : Vec k} {y : Vec d} (hz : z ∈ upper k) (ht : t ∈ upper k) (hy : y ∈ Metric.ball 0 1)
    (he : down z = down t) :
    action N (-z) * H (z,y) = action N (-t) * H (t,y) ∧
      ∀ l (e : Rows r l), value w Q (level a e) (wedge e (H (z,y))) = value w Q (level a e) (wedge e (H (t,y))) := by
  constructor
  · refine agree_periodic (F := fun u => action N (-u) * H (u,y)) ?_ hz ht he
    intro x hx i
    dsimp only
    rw [h.shift (x,y) ⟨hx,hy⟩ i,← mul_assoc,show exp (N i) = action N (Pi.single i 1) by simp [phase],
      ← action_add hn.commute,show -(x+Pi.single i 1)+Pi.single i 1 = -x by abel]
  intro l e
  refine agree_periodic (F := fun u => value w Q (level a e) (wedge e (H (u,y)))) ?_ hz ht he
  intro x hx i
  dsimp only
  rw [h.shift (x,y) ⟨hx,hy⟩ i,value_transport _ _ (h.restrict (base k d).property i).form]

end
end ZilberPink.Coordinates.JointCusp
