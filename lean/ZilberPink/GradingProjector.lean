import ZilberPink.MQSubquotient
import ZilberPink.AVPolarization
import ZilberPink.AVFrame

/-!
# Orthogonal projectors to rational invariant subspaces of a weight-zero Hodge structure
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

def Adj (Q : Matrix (Fin r) (Fin r) ℚ) (X : Mat r) : Prop :=
  Q.map (algebraMap ℚ ℂ) * X = X.transpose * Q.map (algebraMap ℚ ℂ)

structure Projector (Q : Matrix (Fin r) (Fin r) ℚ) (U : Submodule ℂ (Vec r)) where
  val : Mat r
  rational : ∀ σ : ℂ ≃+* ℂ, val.map σ = val
  adj : Adj Q val
  lands : ∀ v, val.mulVec v ∈ U
  fixes : ∀ v ∈ U, val.mulVec v = v

theorem symmetric (h : Polarized 0 a Q B) : (Q.map (algebraMap ℚ ℂ)).transpose = Q.map (algebraMap ℚ ℂ) := by
  ext i j
  have he : Q j i = Q i j := by simpa using h.parity j i
  exact congrArg (algebraMap ℚ ℂ) he

theorem exists_projector (h : Polarized 0 a Q B) (U : Submodule ℂ (Vec r))
    (hr : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U)
    (ht : ∀ z ≠ 0, MapsTo (torusOperator 0 a B z).mulVec U U) :
    ∃ P : Projector Q U, ∀ z ≠ 0, Commute P.val (torusOperator 0 a B z) := by
  obtain ⟨m,i,l,hl,he⟩ := exists_integral_embedding U hr
  let E : IntegralEmbedding r m := ⟨i,l,hl⟩
  change E.space = U at he
  obtain ⟨b,C,hc,hb⟩ := E.exists_frame h.basis (by rwa [he])
  obtain ⟨P,hp,hq⟩ := E.exists_projection h hc hb
  let X := E.A*P.q
  have h' := E.polarized h hc hb
  have hd := MTQuotient.compatible_of_adjoint h h' hb hq
  have hs := congrArg Matrix.transpose hq
  simp only [transpose_mul,transpose_transpose,symmetric h,symmetric h'] at hs
  have hx : Adj Q X := by
    unfold Adj X
    rw [transpose_mul,←Matrix.mul_assoc,←hs,Matrix.mul_assoc,hq,←Matrix.mul_assoc]
  refine ⟨⟨X,?_,hx,?_,?_⟩,?_⟩
  · intro σ
    rw [show X = E.A * P.q from rfl,Matrix.map_mul,E.rational_A,P.rational_q]
  · intro v
    rw [←he,show X = E.A*P.q from rfl,←mulVec_mulVec]
    exact E.mem_space _
  · intro v hv
    obtain ⟨u,rfl⟩ := (he.symm ▸ hv : v ∈ E.space)
    change (E.A*P.q).mulVec (E.A.mulVec u) = E.A.mulVec u
    rw [mulVec_mulVec,Matrix.mul_assoc,←hp,P.right_inv,Matrix.mul_one]
  intro z hz
  change (E.A*P.q)*_ = _*(E.A*P.q)
  rw [Matrix.mul_assoc,hd z hz,←Matrix.mul_assoc,hb z hz,Matrix.mul_assoc]

end
end ZilberPink.Coordinates.GradingProjector
