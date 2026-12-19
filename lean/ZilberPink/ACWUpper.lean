import ZilberPink.ACWRaise

/-!
# Upper triangular operators for the nilpotent grading

The commutator of the common part with the weight grading
is itself a raising operator.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

variable (D : Chains N)

theorem entry_comm (A : Mat r) (s t : D.Index) :
    D.B.coord s ((comm D.Y A).mulVec (D.B t)) =
      ((D.grade s:ℂ)-D.grade t) * D.B.coord s (A.mulVec (D.B t)) := by
  rw [comm,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,map_sub,D.Y_basis,mulVec_smul,map_smul,
    Chains.Y,D.graded_coord,smul_eq_mul,sub_mul]

theorem Relations.triangular (h : Relations w a Q B N D.Y) (s t : D.Index) (he : D.grade s < D.grade t) :
    D.B.coord s ((upperPart w a B N).mulVec (D.B t)) = 0 := by
  have hn := entry_comm D (sharp w a B N) s t
  rw [h.raise D,smul_mulVec,map_smul,smul_eq_mul] at hn
  have hh : D.B.coord s ((sharp w a B N).mulVec (D.B t)) = 0 := by
    by_contra ht
    have hb : (2:ℂ) = (D.grade s:ℂ) - D.grade t := mul_right_cancel₀ ht hn
    have hh : (2:ℤ) = D.grade s-D.grade t := by exact_mod_cast hb
    omega
  have hv := entry_comm D (upperPart w a B N) s t
  rw [h.upper_comm D,smul_mulVec,map_smul,hh,smul_zero] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne he.ne))

def high (k : ℤ) (u : Vec r) : Prop := ∀ s, D.grade s < k → D.B.coord s u = 0

theorem Relations.high (h : Relations w a Q B N D.Y) {k : ℤ} {u : Vec r} (hu : high D k u) :
    high D k ((upperPart w a B N).mulVec u) := by
  classical
  intro s hs
  rw [← D.B.sum_repr u,mulVec_sum,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [mulVec_smul,map_smul]
  by_cases ht : D.grade t < k
  · rw [← Module.Basis.coord_apply,hu t ht,zero_smul]
  rw [h.triangular D s t (by omega),smul_zero]

def coupled (k : ℤ) (u v : Vec r) : Prop := high D k u ∧ high D k v ∧ high D (k+1) (u-v)

def act (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (b : ℂ) (j : ℤ) (u : Vec r) :=
  (upperPart w a B N + b • D.Y).mulVec u + (j:ℂ) • u

theorem act_coord (b : ℂ) (j t : ℤ) (u : Vec r) (s : D.Index) :
    D.B.coord s (act D w a B b j u - (t:ℂ) • u) =
      D.B.coord s ((upperPart w a B N).mulVec u) + (b*(D.grade s:ℂ) + j - t) * D.B.coord s u := by
  simp only [act,add_mulVec,smul_mulVec,map_add,map_sub,map_smul,smul_eq_mul,Chains.Y,D.graded_coord]
  ring

theorem eq_coord {k : ℤ} {u v : Vec r} (hh : coupled D k u v) (s : D.Index) (hs : D.grade s ≤ k) :
    D.B.coord s u = D.B.coord s v := by
  have he := hh.2.2 s (by omega)
  rwa [map_sub,sub_eq_zero] at he

theorem Relations.advance (h : Relations w a Q B N D.Y) {k : ℤ} {u v : Vec r} (hh : coupled D k u v)
    (j : ℤ) : coupled D k (act D w a B 1 0 u - (j:ℂ) • u) (act D w a B (-1) (2*k) v - (j:ℂ) • v) := by
  refine ⟨fun s hs => ?_,fun s hs => ?_,fun s hs => ?_⟩
  · rw [act_coord,h.high D hh.1 s hs,hh.1 s hs,mul_zero,add_zero]
  · rw [act_coord,h.high D hh.2.1 s hs,hh.2.1 s hs,mul_zero,add_zero]
  have he := h.high D hh.2.2 s hs
  rw [mulVec_sub,map_sub,sub_eq_zero] at he
  rw [map_sub,act_coord,act_coord,he,eq_coord D hh s (by omega)]
  by_cases ht : D.grade s < k
  · rw [hh.2.1 s ht]
    ring
  have ht' : D.grade s = k := by omega
  rw [ht']
  push_cast
  ring

end
end ZilberPink.Coordinates.SplitLimit
