import ZilberPink.MDGram
import ZilberPink.Similitude

/-!
# Invariant complements over the complex numbers

An invariant subspace of a rational similitude group containing
a polarized torus has an invariant complement. The space
itself need not be defined over the rationals.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

include hG in
theorem exists_invariant_complement (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hQ : G ⊆ similitudeGroup Q) (U : Submodule ℂ (Vec r)) (hu : ∀ T ∈ G, MapsTo T.mulVec U U) :
    ∃ W : Submodule ℂ (Vec r), Disjoint U W ∧ U ⊔ W = ⊤ ∧ ∀ T ∈ G, MapsTo T.mulVec W W := by
  obtain ⟨E, he⟩ := ComplexEmbedding.exists_space U
  have hE (T : Mat r) (ht : T ∈ G) : E.Preserves T := E.preserves_iff.mpr (by rw [he]; exact hu T ht)
  let P := (Q.map (algebraMap ℚ ℂ)).transpose
  let K := E.A.conjTranspose * P
  let H := K * E.A
  have hh : IsUnit H.det := E.gram_unit hB (hE _ (hT (torusOperator_mem w a B hB.basis Complex.I_ne_zero)))
  refine ⟨K.mulVecLin.ker, ?_, ?_, ?_⟩
  · apply Submodule.disjoint_def.mpr
    intro v hv hv'
    rw [← he] at hv
    obtain ⟨u, rfl⟩ := hv
    change K.mulVec (E.A.mulVec u) = 0 at hv'
    rw [Matrix.mulVec_mulVec] at hv'
    have hz : u = 0 := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hh)
      (hv'.trans (Matrix.mulVec_zero H).symm)
    rw [hz, map_zero]
  · apply top_unique
    intro v _
    let u := H⁻¹.mulVec (K.mulVec v)
    refine Submodule.mem_sup.mpr ⟨E.A.mulVec u, he.le (E.mem_space u), v - E.A.mulVec u, ?_, by abel⟩
    change K.mulVec (v - E.A.mulVec u) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    change K.mulVec v - H.mulVec (H⁻¹.mulVec (K.mulVec v)) = 0
    rw [Matrix.mulVec_mulVec, H.mul_nonsing_inv hh, Matrix.one_mulVec, sub_self]
  intro T ht v hv
  obtain ⟨_, c, _, hc⟩ := hQ ht
  have hs : T.transpose * P * T = c • P := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.transpose_smul, P] using
      congrArg Matrix.transpose hc
  let D := (T⁻¹).map (starRingAut (R := ℂ))
  have hd := hE D (hG.map_mem (starRingAut (R := ℂ)) (hG.inv_mem ht))
  have hd' : D.conjTranspose = T⁻¹.transpose := Matrix.ext fun i j => star_star (T⁻¹ j i)
  have hi : (D * E.A).conjTranspose * T.transpose = E.A.conjTranspose := by
    rw [Matrix.conjTranspose_mul, hd', Matrix.mul_assoc, ← Matrix.transpose_mul,
      T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hG.det_ne ht)), Matrix.transpose_one, Matrix.mul_one]
  have hk : K * T = c • ((E.l D).conjTranspose * K) := by
    calc
      _ = (D * E.A).conjTranspose * (T.transpose * P * T) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]
      _ = _ := by rw [hs, hd, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_assoc]
  change K.mulVec (T.mulVec v) = 0
  change K.mulVec v = 0 at hv
  rw [Matrix.mulVec_mulVec, hk, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]

end ZilberPink.Coordinates.RationalGroup
