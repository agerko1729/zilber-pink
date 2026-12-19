import ZilberPink.ZTCharacter
import ZilberPink.MRTransport
import ZilberPink.GOTransport

/-!
# Comparing characters after a change of fiber

Equality is independent of the chosen point. It passes to
endomorphisms even if the two original weights differ.
-/

namespace ZilberPink.Coordinates

open scoped Kronecker

theorem EndHodge.trace_action {r : ℕ} (A : Mat r) :
    (EndHodge.action A).trace = A.trace * A⁻¹.trace := by
  let C := A ⊗ₖ A⁻¹.transpose
  have he : (EndHodge.action A).trace = C.trace :=
    (finProdFinEquiv : Fin r × Fin r ≃ Fin (r*r)).symm.sum_comp (fun i => C i i)
  rw [he,show C = A ⊗ₖ A⁻¹.transpose from rfl,Matrix.trace_kronecker,Matrix.trace_transpose]

theorem HodgeSum.trace_block {r s : ℕ} (A : Mat r) (B : Mat s) :
    (HodgeSum.block A B).trace = A.trace + B.trace := by
  change (∑ i, HodgeSum.block A B i i) = (∑ i, A i i) + (∑ i, B i i)
  rw [Fin.sum_univ_add]
  simp only [HodgeSum.block_ll,HodgeSum.block_rr]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

def EqualLoopTraces : Prop :=
  ∀ x : X, ∀ γ : Path (M.point x) (M.point x), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace

theorem trace_prefixed {x y : M.Points} (η : Path y x) (γ : Path x x) :
    (V.transportChange ((η.trans γ).trans η.symm)).l.trace = (V.transportChange γ).l.trace := by
  rw [transportChange_trans_mul,transportChange_trans_mul,RationalChange.mul_l,RationalChange.mul_l,
    transportChange_symm_l,Matrix.trace_mul_comm,mul_assoc,RationalChange.lv,mul_one]

theorem trace_end_transport {x : X} (γ : Path (M.point x) (M.point x)) :
    (V.endomorphisms.transportChange γ).l.trace =
      (V.transportChange γ).l.trace * (V.transportChange γ.symm).l.trace := by
  rw [end_transport,EndHodge.trace_action,Matrix.inv_eq_right_inv (V.transportChange γ).lv,transportChange_symm_l]

theorem equalLoopTraces_of_pointed [IrreducibleSpace X] {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points)
    (w : Y) (he : V.pointedCharacter e w = W.pointedCharacter e w) : V.EqualLoopTraces W := by
  have h (γ : Path (e w) (e w)) : (V.transportChange γ).l.trace = (W.transportChange γ).l.trace := by
    let δ := (γ.map e.symm.continuous).cast (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm
    have hh : δ.map e.continuous = γ := by ext t; exact e.apply_symm_apply (γ t)
    rw [← hh,← V.loopMatrices_path,← W.loopMatrices_path,V.pointedCharacter_spec,W.pointedCharacter_spec,he]
  letI := M.pathConnected_points
  intro x γ
  let η := PathConnectedSpace.somePath (e w) (M.point x)
  simpa only [trace_prefixed] using h ((η.trans γ).trans η.symm)

variable {V W} (h : V.EqualLoopTraces W)

include h

theorem EqualLoopTraces.symm : W.EqualLoopTraces V := fun x γ => (h x γ).symm

theorem EqualLoopTraces.endomorphisms : V.endomorphisms.EqualLoopTraces W.endomorphisms := by
  intro x γ
  rw [trace_end_transport,trace_end_transport,h x γ,h x γ.symm]

theorem EqualLoopTraces.pullback {Y : Type} [TopologicalSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
    {f : Y → X} (hf : N.RegularInCharts M f) : (V.pullback hf).EqualLoopTraces (W.pullback hf) := by
  intro x γ
  rw [pullback_transportChange,pullback_transportChange]
  exact h (f x) (hf.onPath γ)

end Variation
end ZilberPink.Coordinates
