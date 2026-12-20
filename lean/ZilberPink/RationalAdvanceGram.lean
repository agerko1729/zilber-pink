import ZilberPink.GradingProjectorCert
import ZilberPink.GradingProjectorAction

/-!
# An integral Gram determinant clears the projector

The columns need only be independent over the complex numbers.
They are not required to form a basis of the saturated lattice.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

variable {n s : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} {U : Submodule ℂ (Vec n)}

theorem clear_form (Q : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (c : ℂ) (S : Matrix (Fin n) (Fin n) ℤ), c ≠ 0 ∧ S.map (Int.castRingHom ℂ) = c • Q.map (algebraMap ℚ ℂ) := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin n × Fin n => Q z.1 z.2)
  choose v hv using hd
  refine ⟨(d:ℤ),fun i j => v (i,j),Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property),?_⟩
  ext i j
  have h : (v (i,j):ℚ) = (d:ℤ) * Q i j := by simpa [zsmul_eq_mul] using hv (i,j)
  change (v (i,j):ℂ) = ((d:ℤ):ℂ) * (Q i j:ℂ)
  exact_mod_cast h

theorem gram_formula (P : Projector Q U) {S : Mat n} (hS : IsUnit S.det)
    (hP : S * P.val = P.val.transpose * S) {A : Matrix (Fin n) (Fin s) ℂ}
    (ha : LinearIndependent ℂ A.col) (hu : A.mulVecLin.range = U) :
    let G := A.transpose * S * A
    G.det ≠ 0 ∧ G.det • P.val = A * G.adjugate * (A.transpose * S) := by
  let G := A.transpose * S * A
  have hp : P.val * A = A := Matrix.ext_iff_mulVec.mpr fun v => by
    rw [←mulVec_mulVec]
    exact P.fixes _ (hu ▸ (show A.mulVec v ∈ A.mulVecLin.range from ⟨v,rfl⟩))
  have hf (i) : ∃ u, A.mulVec u = P.val.col i := by
    have hh := P.lands (Pi.single i 1)
    rw [mulVec_single_one] at hh
    exact hu.ge hh
  choose b hb using hf
  let B : Matrix (Fin s) (Fin n) ℂ := fun i j => b j i
  have he : A * B = P.val := Matrix.ext fun i j => congrFun (hb j) i
  have hd : B.transpose * G = S * A := by
    unfold G
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,he,←hP,Matrix.mul_assoc,hp]
  have hd' : G * B = A.transpose * S := by
    unfold G
    rw [Matrix.mul_assoc,he,Matrix.mul_assoc,hP,←Matrix.mul_assoc,←transpose_mul,hp]
  have hi : Injective G.mulVec := by
    intro u v huv
    have hh := congrArg B.transpose.mulVec huv
    simp only [mulVec_mulVec,hd] at hh
    rw [←mulVec_mulVec _ S A,←mulVec_mulVec _ S A] at hh
    exact mulVec_injective_iff.mpr ha (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hS) hh)
  refine ⟨((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero,?_⟩
  change G.det • P.val = A * G.adjugate * (A.transpose * S)
  rw [←hd',Matrix.mul_assoc,←Matrix.mul_assoc G.adjugate,adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,he]

theorem gram_clears (P : Projector Q U) (hQ : IsUnit (Q.map (algebraMap ℚ ℂ)).det)
    {c : ℂ} (hc : c ≠ 0) {S : Matrix (Fin n) (Fin n) ℤ} (hS : S.map (Int.castRingHom ℂ) = c • Q.map (algebraMap ℚ ℂ))
    (A : Matrix (Fin n) (Fin s) ℤ) (ha : LinearIndependent ℂ (A.map (Int.castRingHom ℂ)).col)
    (hu : (A.map (Int.castRingHom ℂ)).mulVecLin.range = U) :
    let d := (A.transpose * S * A).det
    d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) := by
  let f := Int.castRingHom ℂ
  let G := A.transpose * S * A
  have hs : IsUnit (S.map f).det := by
    rw [hS,det_smul]
    exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hQ
  have he : S.map f * P.val = P.val.transpose * S.map f := by
    rw [hS,Matrix.smul_mul,Matrix.mul_smul,P.adj]
  have hg : f.mapMatrix G = (A.map f).transpose * S.map f * A.map f := by
    change G.map f = _
    rw [show G = A.transpose * S * A from rfl,Matrix.map_mul,Matrix.map_mul,transpose_map]
  have h := gram_formula P hs he ha hu
  change (let T := (A.map f).transpose * S.map f * A.map f
    T.det ≠ 0 ∧ T.det • P.val = A.map f * T.adjugate * ((A.map f).transpose * S.map f)) at h
  dsimp only at h
  rw [←hg,←f.map_det,←f.map_adjugate] at h
  refine ⟨Int.cast_ne_zero.mp h.1,?_⟩
  have h' : f G.det • P.val = (A * G.adjugate * (A.transpose * S)).map f := by
    rw [h.2,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,transpose_map]
    rfl
  exact fun i j => ⟨_,(congrFun (congrFun h' i) j).symm⟩

end
end ZilberPink.Coordinates.RationalAdvance
