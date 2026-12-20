import ZilberPink.GradingProjector
import ZilberPink.IntegralSpan
import ZilberPink.DetectorPairing
import ZilberPink.TransportChart

/-! Conjugating an orthogonal rational projector by an integral change preserves every clearing denominator. -/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {r : ℕ} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {U U' : Submodule ℂ (Vec r)}

private theorem integral_mul {A C : Mat r} (hA : FixedSpan.Integral A) (hC : FixedSpan.Integral C) :
    FixedSpan.Integral (A*C) := by
  choose a ha using hA
  choose c hc using hC
  intro i j
  exact ⟨∑ k, a i k * c k j,by simp only [Int.cast_sum,Int.cast_mul,ha,hc,Matrix.mul_apply]⟩

theorem integral_conjugate {e : RationalChange r} (hi : e.integral) {A : Mat r} {d : ℂ}
    (hd : FixedSpan.Integral (d • A)) : FixedSpan.Integral (d • e.act A) := by
  rw [RationalChange.act,← Matrix.smul_mul,← Matrix.mul_smul]
  exact integral_mul (integral_mul hi.1 hd) hi.2

def Projector.transport (P : Projector Q U) (e : RationalChange r)
    (hQ : ∀ u v, pairing Q' (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (hU : e.l.mulVec '' (U : Set (Vec r)) = (U' : Set (Vec r))) : Projector Q' U' where
  val := e.act P.val
  rational σ := by
    have hl : e.l.map σ = e.l := by
      ext i j
      obtain ⟨c,h⟩ := e.l_rat i j
      simp [← h]
    have hv : e.v.map σ = e.v := by
      ext i j
      obtain ⟨c,h⟩ := e.v_rat i j
      simp [← h]
    rw [RationalChange.act,Matrix.map_mul,Matrix.map_mul,hl,hv,P.rational]
  adj := by
    let A := Q.map (algebraMap ℚ ℂ)
    let C := Q'.map (algebraMap ℚ ℂ)
    have h : e.l.transpose * C * e.l = A := (pairing_isometry_iff _ _ _).mp hQ
    have h₁ : C * e.l = e.v.transpose * A := by
      rw [←h,←mul_assoc,←mul_assoc,←transpose_mul,e.lv,transpose_one,one_mul]
    have h₂ : e.l.transpose * C = A * e.v := by rw [←h,mul_assoc,e.lv,mul_one]
    have hp : A * P.val = P.val.transpose * A := P.adj
    change C * (e.l*P.val*e.v) = (e.l*P.val*e.v).transpose * C
    simp only [transpose_mul,mul_assoc,h₂]
    rw [←mul_assoc C,h₁,mul_assoc,←mul_assoc A,hp,mul_assoc]
  lands v := by
    change (e.l * P.val * e.v).mulVec v ∈ (U' : Set _)
    rw [←mulVec_mulVec,←mulVec_mulVec,←hU]
    exact ⟨_,P.lands _,rfl⟩
  fixes v hv := by
    obtain ⟨u,hu,rfl⟩ := hU.ge hv
    rw [RationalChange.act,mulVec_mulVec,mul_assoc,e.vl,mul_one,←mulVec_mulVec,P.fixes u hu]

end
end ZilberPink.Coordinates.GradingProjector
