import ZilberPink.ConjugateClosureAction
import ZilberPink.MOTensor

/-!
# Recovering a group from its invariant detector square
-/

namespace ZilberPink.Coordinates.Tensor.LineDetector

open Matrix Filter
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (D : LineDetector G)

/-- Weight zero in the format retains the full square, including mixed entries. -/
def squareAction := Fuchsian.TensorAction.rep r D.m (D.k+D.k) 0

def squareVector := Twist.proj D.m (D.k+D.k) 0 (square D.v)

theorem squareVector_map (σ : ArithmeticAut) : σ ∘ D.squareVector = D.squareVector := by
  have hh (i) : σ (D.v i) = D.v i := by obtain ⟨n,hn⟩ := D.integral i; rw [← hn,map_intCast]
  funext j
  simp only [Function.comp_apply,squareVector,Twist.proj,square,map_mul,hh]

theorem squareAction_fixed {e : RationalChange r} (hi : e.integral) (h : e.l ∈ G) :
    (D.squareAction.F e.l).mulVec D.squareVector = D.squareVector := by
  change (Twist.rep D.m (D.k+D.k) 0 e.l).mulVec _ = _
  unfold squareVector
  rw [rep_proj_square]
  rcases D.sign hi h with he|he
  · rw [he]
  rw [he,show square (-D.v) = square D.v by ext;simp [square]]

theorem mem_of_squareAction {T : Mat r} (hT : T.det ≠ 0)
    (h : (D.squareAction.F T).mulVec D.squareVector = D.squareVector) : T ∈ G := by
  change (Twist.rep D.m (D.k+D.k) 0 T).mulVec _ = _ at h
  unfold squareVector at h
  rw [rep_proj_square] at h
  let v := (rho D.m D.k T).mulVec D.v
  have he (i j) : v i * v j = D.v i * D.v j := by
    obtain ⟨k,hk⟩ := (Twist.mem_range_idx D.m (D.k+D.k) 0 (s:=Fin.append i j)).mpr (by simp)
    have hv := congrFun h k
    simpa only [Twist.proj,Function.comp_apply,hk,square_append] using hv
  obtain ⟨j,hj⟩ : ∃ j, D.v j ≠ 0 := by
    by_contra! hd
    exact D.ne (funext hd)
  have hk : v j ≠ 0 := by
    intro hn
    have hh := he j j
    rw [hn,zero_mul] at hh
    exact mul_ne_zero hj hj hh.symm
  refine (D.detects _).mpr ⟨hT,D.v j / v j,div_ne_zero hj hk,funext fun i => ?_⟩
  change v i = D.v j / v j * D.v i
  rw [div_mul_eq_mul_div,eq_div_iff hk,mul_comm (D.v j)]
  exact he i j

end
end ZilberPink.Coordinates.Tensor.LineDetector
