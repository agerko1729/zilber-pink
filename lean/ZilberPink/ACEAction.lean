import ZilberPink.HodgeBasisSemantics
import ZilberPink.HodgeKernel

/-!
# The span of the action on one tensor format

A common scalar action on a family of vectors extends
linearly to the span of the matrices. This avoids any
need to write a Tate character as a polynomial.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

def HasShortAction (G : Set (Mat r)) (m k H : ℕ) : Prop :=
  ∃ (I : Type) (A : I → Matrix (Word r m k) (Word r m k) ℤ),
    (∀ i s t, ‖(A i s t : ℂ)‖ ≤ H) ∧
    Submodule.span ℂ (range (fun i => (A i).map (Int.castRingHom ℂ))) =
      Submodule.span ℂ (rho m k '' G)

theorem scalar_of_span {W : Type} [Fintype W] (U : Set (W → ℂ)) {S : Set (Matrix W W ℂ)}
    (h : ∀ T ∈ S, ∃ c : ℂ, ∀ v ∈ U, T.mulVec v = c • v)
    {T : Matrix W W ℂ} (hT : T ∈ Submodule.span ℂ S) :
    ∃ c : ℂ, ∀ v ∈ U, T.mulVec v = c • v := by
  induction hT using Submodule.span_induction with
  | mem _ hx => exact h _ hx
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    exact ⟨c+d,fun v hv => by rw [Matrix.add_mulVec,hc v hv,hd v hv,add_smul]⟩
  | smul t _ _ hx =>
    obtain ⟨c,hc⟩ := hx
    exact ⟨t*c,fun v hv => by rw [Matrix.smul_mulVec,hc v hv,mul_smul]⟩

theorem scalar_of_hodge_span (hB : B.det ≠ 0) {v : Word r m k → ℂ}
    (hv : v ∈ hodgeVectors w a B m k p) (hn : v ≠ 0)
    {T : Matrix (Word r m k) (Word r m k) ℂ} (hT : T ∈ Submodule.span ℂ (rho m k '' pointGroup w a B)) :
    ∃ c : ℂ, ∀ u ∈ hodgeVectors w a B m k p, T.mulVec u = c • u := by
  apply scalar_of_span _ _ hT
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨c,_,hc⟩ := common_scalar_of_hodgeVectors hB (fun _ : Fin 1 => hv) P hP
  refine ⟨c,fun u hu => ?_⟩
  have hh : ∀ i, ![v,u] i ∈ hodgeVectors w a B m k p := by
    intro i
    fin_cases i
    · exact hv
    · exact hu
  obtain ⟨d,_,hd⟩ := common_scalar_of_hodgeVectors hB hh P hP
  have he : d • v = c • v := (hd 0).symm.trans (hc 0)
  rw [smul_left_injective ℂ hn he] at hd
  exact hd 1

theorem balanced_of_action_span (hB : Polarized w a Q B) {v : Word r m k → ℂ}
    (hv : IntegralVec v) {S : Set (Matrix (Word r m k) (Word r m k) ℂ)}
    (hs : rho m k '' pointGroup w a B ⊆ Submodule.span ℂ S)
    (h : ∀ T ∈ S, ∃ c : ℂ, T.mulVec v = c • v) : Balanced w a B v := by
  by_cases hn : v = 0
  · simp [hn,Balanced]
  let G := {T : Mat r | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec v = c • v}
  let D : LineDetector G := ⟨m,k,v,hv,hn,fun _ => Iff.rfl⟩
  refine D.balanced_of_torus hB ?_
  intro T hT
  have hi := torus_invertible w a B hB.basis hT
  obtain ⟨c,hc⟩ := scalar_of_span {v} (fun P hP => by simpa using h P hP)
    (hs ⟨T,torus_le_pointGroup w a B hT,rfl⟩)
  have he := hc v rfl
  refine ⟨hi,c,fun he' => hn ?_,he⟩
  have hh := congrArg (rho m k T⁻¹).mulVec he
  rwa [Matrix.mulVec_mulVec,← rho_mul,T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hi),rho_one,
    Matrix.one_mulVec,he',zero_smul,Matrix.mulVec_zero] at hh

end ZilberPink.Coordinates.Tensor
