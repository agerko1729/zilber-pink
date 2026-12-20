import ZilberPink.LineJetOperation
import ZilberPink.AYMonodromy

/-! The trace form of a bilinear operation is functorial under isomorphism. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Matrix PlaneVariation
open scoped Matrix
noncomputable section

variable {r : ℕ} {x y : ℂ} {A B : Data r}

def adjoint (A : Data r) (x : ℂ) : Operation r where
  toFun u := ∑ i, u i • A (some i) x
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem adjoint_apply (u v : Vec r) : (adjoint A x u).mulVec v = bracket A x u v := by
  change (∑ i, u i • A (some i) x).mulVec v = _
  simp only [sum_mulVec,smul_mulVec,bracket]

def traceForm (J : Operation r) : LinearMap.BilinForm ℂ (Vec r) :=
  LinearMap.mk₂ ℂ (fun x y => (J x * J y).trace)
    (by intros; simp only [map_add, add_mul, Matrix.trace_add])
    (by intros; simp only [map_smul, smul_mul_assoc, Matrix.trace_smul])
    (by intros; simp only [map_add, mul_add, Matrix.trace_add])
    (by intros; simp only [map_smul, mul_smul_comm, Matrix.trace_smul])

theorem trace_isometry {J K : Operation r} {M : Mat r} (hd : M.det ≠ 0)
    (h : ∀ u v, M.mulVec ((J u).mulVec v) = (K (M.mulVec u)).mulVec (M.mulVec v)) :
    Mᵀ * (traceForm K).toMatrix' * M = (traceForm J).toMatrix' := by
  have hu := isUnit_iff_ne_zero.mpr hd
  have he (u : Vec r) : K (M.mulVec u) = M * J u * M⁻¹ := by
    have hm : M * J u = K (M.mulVec u) * M := by
      ext i j
      have hh := h u (Pi.single j 1)
      rw [mulVec_mulVec,mulVec_mulVec,mulVec_single_one,mulVec_single_one] at hh
      exact congrFun hh i
    rw [hm,mul_assoc,M.mul_nonsing_inv hu,mul_one]
  have eq : (traceForm K).comp M.toLin' M.toLin' = traceForm J := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change (K (M.mulVec u) * K (M.mulVec v)).trace = (J u * J v).trace
    rw [he u,he v,show (M * J u * M⁻¹) * (M * J v * M⁻¹) = M * (J u * J v) * M⁻¹ by
      simp only [mul_assoc,M.nonsing_inv_mul_cancel_left _ hu],trace_mul_comm,← mul_assoc,M.nonsing_inv_mul hu,one_mul]
  rw [LinearMap.BilinForm.mul_toMatrix'_mul,transpose_transpose,eq]

def killing (A : Data r) (x : ℂ) : Mat r := (traceForm (adjoint A x)).toMatrix'

theorem killing_apply (i j : Fin r) :
    killing A x i j = (A (some i) x * A (some j) x).trace := by
  have ht (k : Fin r) : adjoint A x (Pi.single k 1) = A (some k) x := by
    change (∑ i, (Pi.single k 1 : Vec r) i • A (some i) x) = _
    simp [Pi.single_apply]
  rw [killing,LinearMap.BilinForm.toMatrix'_apply]
  change (adjoint A x _ * adjoint A x _).trace = _
  rw [ht,ht]

theorem killing_isometry {M : Mat r} (hd : M.det ≠ 0)
    (h : BracketMap M (bracket A x) (bracket B y)) :
    Mᵀ * killing B y * M = killing A x :=
  trace_isometry hd fun u v => by rw [adjoint_apply,adjoint_apply,h]

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
