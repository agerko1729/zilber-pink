import ZilberPink.YPMonodromy
import ZilberPink.MNTransport

/-!
# Integral traces on a pointed model of the classical base
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M r) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) (w : Y)

noncomputable def pointedCharacter : FundamentalGroup Y w → ℤ :=
  (V.loopMatrices_integral_trace e w).choose

theorem pointedCharacter_spec (a : FundamentalGroup Y w) :
    (V.loopMatrices e w a).trace = (V.pointedCharacter e w a : ℂ) :=
  (V.loopMatrices_integral_trace e w).choose_spec a

theorem path_trace_of_pointed (he : V.pointedCharacter e w = W.pointedCharacter e w)
    (γ : Path (e w) (e w)) : (V.transportChange γ).l.trace = (W.transportChange γ).l.trace := by
  let δ := (γ.map e.symm.continuous).cast (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm
  have hh : δ.map e.continuous = γ := by ext t; exact e.apply_symm_apply (γ t)
  rw [← hh, ← V.loopMatrices_path, ← W.loopMatrices_path, V.pointedCharacter_spec, W.pointedCharacter_spec, he]

theorem rationalIso_of_pointed [IrreducibleSpace X] (hs : M.Smooth)
    (he : V.pointedCharacter e w = W.pointedCharacter e w) : Nonempty (V.RationalTransportIso W) :=
  (V.loop_trace_iff_rationalTransportIso W (M.value (e w)) hs).mp (V.path_trace_of_pointed W e w he)

end ZilberPink.Coordinates.Variation
