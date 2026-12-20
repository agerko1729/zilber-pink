import ZilberPink.SpinLiftChange

/-!
# A rational isotropic ternary form splits off a hyperbolic plane
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

abbrev QVec := Fin 3 → ℚ
def qpair (Q : Square 3 ℚ) (v u : QVec) := v ⬝ᵥ Q.mulVec u
def Isotropic (Q : Square 3 ℚ) := ∃ v : QVec, v ≠ 0 ∧ qpair Q v v = 0

variable {Q : Square 3 ℚ}

theorem qpair_symm (hQ : Q.transpose = Q) (x y : QVec) : qpair Q x y = qpair Q y x := by
  rw [qpair,dotProduct_mulVec,←hQ,vecMul_transpose,dotProduct_comm,hQ]
  rfl

theorem qpair_add (x y z : QVec) : qpair Q (x+y) z = qpair Q x z + qpair Q y z := add_dotProduct _ _ _
theorem qpair_smul (t : ℚ) (x z : QVec) : qpair Q (t • x) z = t * qpair Q x z := smul_dotProduct _ _ _
theorem qpair_right_add (x y z : QVec) : qpair Q x (y+z) = qpair Q x y + qpair Q x z := by
  rw [qpair,mulVec_add,dotProduct_add];rfl
theorem qpair_right_smul (t : ℚ) (x z : QVec) : qpair Q x (t • z) = t * qpair Q x z := by
  rw [qpair,mulVec_smul,dotProduct_smul];rfl

theorem qpair_exists (hn : Q.det ≠ 0) {u : QVec} (hu : u ≠ 0) : ∃ v, qpair Q u v = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  refine ⟨Q⁻¹.mulVec (Pi.single i (u i)⁻¹),?_⟩
  rw [qpair,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mulVec,dotProduct_single,
    mul_inv_cancel₀ hi]

theorem qpair_orthogonal (u v : QVec) : ∃ w, w ≠ 0 ∧ qpair Q u w = 0 ∧ qpair Q v w = 0 := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := ![u,v]
  have hn : ¬Injective (A*Q).mulVecLin := by
    intro h
    have hm := LinearMap.finrank_le_finrank_of_injective h
    simp at hm
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨w,hw,hne⟩ := hn
  change (A*Q).mulVec w = 0 at hw
  rw [←mulVec_mulVec] at hw
  exact ⟨w,hne,congrFun hw 0,congrFun hw 1⟩

theorem Isotropic.split (h : Isotropic Q) (hQ : Q.transpose = Q) (hn : Q.det ≠ 0) :
    ∃ u v w, qpair Q u u = 0 ∧ qpair Q v v = 0 ∧ qpair Q u v = 1 ∧
      qpair Q u w = 0 ∧ qpair Q v w = 0 ∧ qpair Q w w ≠ 0 := by
  obtain ⟨u,hu,huu⟩ := h
  obtain ⟨x,hx⟩ := qpair_exists hn hu
  let v := x + (-qpair Q x x / 2) • u
  have huv : qpair Q u v = 1 := by simp [v,qpair_right_add,qpair_right_smul,huu,hx]
  have hvv : qpair Q v v = 0 := by
    simp only [v,qpair_add,qpair_right_add,qpair_smul,qpair_right_smul,huu,qpair_symm hQ x u,hx]
    ring
  obtain ⟨w,hw,huw,hvw⟩ := qpair_orthogonal (Q:=Q) u v
  by_cases hww : qpair Q w w = 0
  · obtain ⟨y,hy⟩ := qpair_exists hn hw
    let t := y + (-qpair Q u y) • v + (-qpair Q v y) • u
    have hut : qpair Q u t = 0 := by simp only [t,qpair_right_add,qpair_right_smul,huv,huu];ring
    have hvt : qpair Q v t = 0 := by simp only [t,qpair_right_add,qpair_right_smul,qpair_symm hQ v u,huv,hvv];ring
    have hwt : qpair Q w t = 1 := by
      simp only [t,qpair_right_add,qpair_right_smul,qpair_symm hQ w v,hvw,qpair_symm hQ w u,huw,hy];ring
    by_cases htt : qpair Q t t = 0
    · refine ⟨u,v,w+t,huu,hvv,huv,by simp [qpair_right_add,huw,hut],by simp [qpair_right_add,hvw,hvt],?_⟩
      simp [qpair_add,qpair_right_add,hww,htt,hwt,qpair_symm hQ t w]
    exact ⟨u,v,t,huu,hvv,huv,hut,hvt,htt⟩
  exact ⟨u,v,w,huu,hvv,huv,huw,hvw,hww⟩

end
end ZilberPink.Fuchsian.SpinSquare
