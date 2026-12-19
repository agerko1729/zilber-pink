import ZilberPink.ACQPolar

/-!
# The squared Hodge norm after tensoring with the elliptic line
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum DiskMetric
open scoped Topology

noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {z : ℂ}

private def line (t : ℂ) : Vec r →ₗ[ℂ] Vec (r+r) where
  toFun v := Fin.append v (t • v)
  map_add' u v := by ext i; induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' c v := by ext i; induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,mul_left_comm]

private theorem union_line (z : ℂ) (u v : Vec r) : unionVec z u v = line z u + line (star z) v := by
  ext i
  induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,unionVec,mix,line]

private theorem zero_piece (a : Fin r → ℤ) (B : Mat r) (p : ℤ) : 0 ∈ piece a B p :=
  ⟨0,fun _ _ => rfl,mulVec_zero _⟩

private theorem dual_line (hB : Polarized w a Q B) (hz : 0 < z.im) (t R : ℂ) (d : ℤ)
    (hp : ∀ p, Complex.I^(2*(p+d)-(w+1)) = R * Complex.I^(2*p-w))
    (h : ∀ p u, u ∈ piece a B p → line t u ∈ piece (label a) (elliptic z B) (p+d)) (v : Vec r) :
    dual (w+1) (label a) (elliptic z B) (line t v) = line t (R • dual w a B v) := by
  have he (p) (u : Vec r) (hu : u ∈ piece a B p) :
      dual (w+1) (label a) (elliptic z B) (line t u) = line t (R • dual w a B u) := by
    unfold dual
    rw [weil_piece (elliptic_polarized hB hz) (h p u hu),weil_piece hB hu,hp,smul_smul,map_smul]
  rw [← sum_hodgeComponent a hB.basis v]
  simp only [map_sum,dual,mulVec_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => he p _ (hodgeComponent_mem ..)

private theorem dual_union (hB : Polarized w a Q B) (hz : 0 < z.im) (u v : Vec r) :
    dual (w+1) (label a) (elliptic z B) (unionVec z u v) =
      unionVec z (Complex.I • dual w a B u) (-Complex.I • dual w a B v) := by
  have h₁ := dual_line hB hz z Complex.I 1 (fun p => by
    rw [show 2*(p+1)-(w+1) = (2*p-w)+1 by omega,zpow_add_one₀ Complex.I_ne_zero,mul_comm])
    (fun p x hx => (elliptic_piece ..).mpr
      ⟨x,by simpa using hx,0,zero_piece ..,by simp [union_line]⟩) u
  have h₂ := dual_line hB hz (star z) (-Complex.I) 0 (fun p => by
    rw [show 2*(p+0)-(w+1) = -1+(2*p-w) by omega,zpow_add₀ Complex.I_ne_zero]
    simp)
    (fun p x hx => (elliptic_piece ..).mpr
      ⟨0,zero_piece ..,x,by simpa using hx,by simp [union_line]⟩) v
  rw [union_line,union_line,← h₁,← h₂]
  exact mulVec_add ..

theorem sq_eq (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (u : Vec r) :
    sq w a Q B u = (pairing Q (dual w a B u) (star u)).re := by
  simp only [DiskMetric.sq,MetricCompact.quadratic,weilForm,← mulVec_mulVec,
    dotProduct_transpose_mulVec,dual,pairing_eq_dotProduct]

theorem elliptic_sq (hB : Polarized w a Q B) (hz : 0 < z.im) (u v : Vec r) :
    sq (w+1) (label a) (polar Q) (elliptic z B) (unionVec z u v) =
      2 * z.im * (sq w a Q B u + sq w a Q B v) := by
  rw [sq_eq,dual_union hB hz,union_star,union_pair,sq_eq,sq_eq]
  simp only [pairing_eq_dotProduct,smul_dotProduct,smul_eq_mul]
  have he (x y : ℂ) : ((star z - z) * (Complex.I * x - -Complex.I * y)).re = 2*z.im*(x.re+y.re) := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  exact he _ _

theorem exists_union (hz : 0 < z.im) (v : Vec (r+r)) : ∃ x y, unionVec z x y = v := by
  let A := double z 1 (star z) (1:Mat r)
  have hd : A.det ≠ 0 := double_det (by simp) (by simpa using im_ne hz)
  let u := A⁻¹.mulVec v
  have he : A.mulVec u = v := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  exact ⟨left u,right u,by simpa only [A,double_apply,one_mulVec,unionVec] using he⟩

end
end ZilberPink.Coordinates.WeightEstimate
