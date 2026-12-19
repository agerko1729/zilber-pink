import ZilberPink.ACQChains

/-!
# Diagonal operators in the rational nilpotent grading
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Module Matrix

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N)

theorem matrix_ext {A B : Mat r} (h : ∀ s, A.mulVec (D.B s) = B.mulVec (D.B s)) : A = B := by
  have he : A.mulVecLin = B.mulVecLin := D.B.ext h
  ext i j
  have hh := LinearMap.congr_fun he (Pi.single j 1)
  change A.mulVec _ = B.mulVec _ at hh
  simpa using congrFun hh i

def graded (f : ℤ → ℂ) : Mat r := LinearMap.toMatrix' (D.B.constr ℂ (fun s => f (D.grade s) • D.B s))

def Y := D.graded fun k => (k:ℂ)

def project (k : ℤ) := D.graded fun j => if j = k then 1 else 0

def dilation (a : ℂ) := D.graded fun k => a^k

theorem graded_basis (f : ℤ → ℂ) (s : D.Index) :
    (D.graded f).mulVec (D.B s) = f (D.grade s) • D.B s := by
  rw [graded,LinearMap.toMatrix'_mulVec,Basis.constr_basis]

theorem Y_basis (s : D.Index) : D.Y.mulVec (D.B s) = (D.grade s:ℂ) • D.B s :=
  D.graded_basis _ _

theorem graded_coord (f : ℤ → ℂ) (s : D.Index) (v : Vec r) :
    D.B.coord s ((D.graded f).mulVec v) = f (D.grade s) * D.B.coord s v := by
  classical
  have he : (D.B.coord s).comp (D.graded f).mulVecLin = f (D.grade s) • D.B.coord s := by
    apply D.B.ext
    intro j
    change D.B.coord s ((D.graded f).mulVec (D.B j)) = _
    rw [D.graded_basis,map_smul,LinearMap.smul_apply,Basis.coord_apply,Basis.repr_self_apply]
    split
    · subst j; rfl
    simp only [smul_zero]
  exact LinearMap.congr_fun he v

theorem graded_shift (f : ℤ → ℂ) : D.graded f * N = N * D.graded (fun k => f (k-2)) := by
  apply D.matrix_ext
  rintro ⟨i,j⟩
  simp only [← mulVec_mulVec,D.graded_basis,mulVec_smul]
  have he := D.shifted i j 1
  rw [pow_one] at he
  rw [he]
  split
  · rw [D.graded_basis]
    congr 2
    simp only [grade,Nat.cast_add,Nat.cast_one]
    ring
  rw [mulVec_zero,smul_zero]

theorem Y_comm : D.Y * N - N * D.Y = (-2:ℂ) • N := by
  rw [Y,D.graded_shift]
  apply D.matrix_ext
  intro s
  simp only [sub_mulVec,← mulVec_mulVec,smul_mulVec,D.graded_basis,mulVec_smul,Int.cast_sub,Int.cast_ofNat]
  module

theorem dilation_comm (a : ℂ) (ha : a ≠ 0) : D.dilation a * (a^2 • N) = N * D.dilation a := by
  rw [mul_smul_comm,dilation,D.graded_shift]
  apply D.matrix_ext
  intro s
  simp only [smul_mulVec,← mulVec_mulVec,D.graded_basis,mulVec_smul,smul_smul]
  rw [← zpow_natCast,← zpow_add₀ ha]
  simp

theorem dilation_inv (a : ℂ) (ha : a ≠ 0) : D.dilation a * D.dilation a⁻¹ = 1 := by
  apply D.matrix_ext
  intro s
  simp only [← mulVec_mulVec,dilation,D.graded_basis,mulVec_smul,smul_smul,one_mulVec]
  rw [← mul_zpow,inv_mul_cancel₀ ha,_root_.one_zpow,one_smul]

theorem basis_fixed {σ : ℂ ≃+* ℂ} (hσ : σ.mapMatrix N = N) (s : D.Index) : σ ∘ D.B s = D.B s := by
  have he : σ ∘ D.v s.1 = D.v s.1 := by
    funext j
    obtain ⟨q,hq⟩ := D.rat s.1 j
    simp [← hq]
  rw [D.basis_eq]
  have hp : σ.mapMatrix (N^s.2.val) = N^s.2.val := by rw [map_pow,hσ]
  funext j
  change σ.toRingHom ((N^s.2.val).mulVec (D.v s.1) j) = _
  rw [σ.toRingHom.map_mulVec]
  change (σ.mapMatrix (N^s.2.val)).mulVec (σ ∘ D.v s.1) j = _
  rw [hp,he]

theorem graded_fixed {σ : ℂ ≃+* ℂ} (hσ : σ.mapMatrix N = N) {f : ℤ → ℂ} (hf : ∀ k, σ (f k) = f k) :
    σ.mapMatrix (D.graded f) = D.graded f := by
  apply D.matrix_ext
  intro s
  have he := D.basis_fixed hσ s
  funext j
  have hp := σ.toRingHom.map_mulVec (D.graded f) (D.B s) j
  change σ ((D.graded f).mulVec (D.B s) j) = (σ.mapMatrix (D.graded f)).mulVec (σ ∘ D.B s) j at hp
  rw [he] at hp
  rw [← hp,D.graded_basis,Pi.smul_apply,smul_eq_mul,map_mul,hf,
    show σ (D.B s j) = D.B s j from congrFun he j]

end
end ZilberPink.Coordinates.WeightEstimate.Chains
