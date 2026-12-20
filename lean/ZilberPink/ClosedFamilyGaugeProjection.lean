import ZilberPink.ClosedFamilyGauge
import ZilberPink.ClosedFamilyLoops

/-! A projection commuting with the loops acts as the identity on the image of a degenerate metric under the inverse pairing. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

open PathCover AffineLine

def HasProjections (S : Set (Mat r)) : Prop :=
  ∀ U : Submodule ℂ (Vec r), (∀ T ∈ S, MapsTo T.mulVec U U) →
    ∃ M : Mat r, (∀ v, M.mulVec v ∈ U) ∧ (∀ v ∈ U, M.mulVec v = v) ∧
      ∀ T ∈ S, T*M=M*T

theorem Sample.projections {P : Finset ℂ} {x : punctured P} (s : Sample x w a Q) :
    HasProjections (Set.range (imageMatrix (A:=plane P) s.rep)) := by
  rw [s.range_eq,Sample.matrices,Variation.loopMatrices_range]
  intro U hU
  obtain ⟨M,hM,hm,h⟩ := s.V.exists_loop_projection (smooth s.D) _ U
    (fun e he => hU _ ⟨e,he,rfl⟩)
  exact ⟨M,hM,hm,by rintro _ ⟨e,he,rfl⟩; exact h e he⟩

variable {S : Set (Mat r)} {B Y J : Mat r}

theorem form_invertible (hB : Polarized w a Q B) : (Qc).det ≠ 0 := by
  have he : (Q.det : ℂ) = (Qc).det := (algebraMap ℚ ℂ).map_det Q
  rw [←he]
  exact_mod_cast hB.nondegenerate

theorem form_transpose (hB : Polarized w a Q B) : (Qc).transpose = (-1 : ℂ)^w • Qc := by
  ext i j
  change (Q j i : ℂ) = (-1 : ℂ)^w * (Q i j : ℂ)
  rw [hB.parity j i]
  push_cast
  rfl

theorem form_real : (Qc).map cc = Qc := by ext i j; simp

theorem real_projection (hs : HasProjections S) (hr : ∀ T ∈ S, T.map cc = T)
    (hy : Y.map cc = Y) (hj : J.map cc = J) (hz : Y*J=0)
    (hk : ∀ T ∈ S, MapsTo T.mulVec Y.mulVecLin.ker Y.mulVecLin.ker) :
    ∃ M : Mat r, M.map cc=M ∧ Y*M=0 ∧ M*J=J+J ∧ ∀ T ∈ S, T*M=M*T := by
  obtain ⟨P,hu,hv,hP⟩ := hs Y.mulVecLin.ker hk
  have he : Y*P=0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec,zero_mulVec]
    exact hu v
  have hf : P*J=J := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec]
    apply hv
    change Y.mulVec (J.mulVec v)=0
    rw [mulVec_mulVec,hz,zero_mulVec]
  have he' : Y*P.map cc=0 := by
    simpa [Matrix.map_mul,hy] using congrArg (fun Z : Mat r => Z.map cc) he
  have hf' : P.map cc*J=J := by
    simpa [Matrix.map_mul,hj] using congrArg (fun Z : Mat r => Z.map cc) hf
  refine ⟨P+P.map cc,?_,by rw [mul_add,he,he',add_zero],by rw [add_mul,hf,hf'],fun T hT => ?_⟩
  · ext i j
    simp [add_comm]
  have hh : T*P.map cc=P.map cc*T := by
    simpa only [Matrix.map_mul,hr T hT] using congrArg (fun Z : Mat r => Z.map cc) (hP T hT)
  rw [mul_add,add_mul,hP T hT,hh]

end
end ZilberPink.Coordinates.ClosedFamily
