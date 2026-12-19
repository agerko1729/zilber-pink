import ZilberPink.CornerStepBlocks
import ZilberPink.MovingTestSemicontinuity
import Mathlib.Logic.Equiv.Fintype

/-! # Matching rows of an adapted frame to the columns of a Hodge step -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Module Matrix WeightEstimate

variable {r : ℕ} {B : Mat r} {a : Fin r → ℤ} {p : ℤ}
    {b : Basis (Fin r) ℂ (Vec r)} {s : Finset (Fin r)}

theorem step_rank (a : Fin r → ℤ) (p : ℤ) (hd : B.det ≠ 0) :
    finrank ℂ (stepSpace a B p) = (Finset.univ.filter (fun i => p ≤ a i)).card := by
  let b := Pi.basisFun ℂ (Fin r)
  have he : stepSpace a (1 : Mat r) p = block b (Finset.univ.filter fun i => p ≤ a i) := by
    ext v
    rw [mem_block]
    change v ∈ step a (1 : Mat r) p ↔ _
    simp only [mem_step_iff a _ (by simp : IsUnit (1 : Mat r).det),inv_one,one_mulVec,b,
      Finset.mem_filter,Finset.mem_univ,true_and,Basis.coord_apply,Pi.basisFun_repr]
  rw [finrank_step_eq a p hd (by simp : (1 : Mat r).det ≠ 0),he,block_rank]

theorem exists_match (hd : B.det ≠ 0) (hs : stepSpace a B p = block b s) :
    ∃ e : Equiv.Perm (Fin r), ∀ i, e i ∈ s ↔ p ≤ a i := by
  classical
  let t := Finset.univ.filter (fun i => p ≤ a i)
  have he : t.card = s.card := by rw [← step_rank a p hd,hs,block_rank]
  let f : t ≃ s := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using he)
  refine ⟨f.extendSubtype,fun i => ?_⟩
  rw [← show i ∈ t ↔ p ≤ a i by simp [t]]
  exact ⟨fun hi => by by_contra ht;exact f.extendSubtype_not_mem i ht hi, f.extendSubtype_mem i⟩

theorem sum_match (P : Fin r → Prop) [DecidablePred P] (e : Equiv.Perm (Fin r))
    (he : ∀ i, e i ∈ s ↔ P i) (m : Fin r → ℤ) :
    (∑ i, if P i then m (e i) else 0) = ∑ i ∈ s, m i := by
  have hh := Equiv.sum_comp e fun i => if i ∈ s then m i else 0
  simpa [he] using hh

end ZilberPink.Coordinates.JointCusp.Corner
