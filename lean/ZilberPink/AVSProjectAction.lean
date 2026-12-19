import ZilberPink.AVSProjectMap
import ZilberPink.AVSRealization

/-!
# Compatibility of the projector with the two actions

Independent left and right multiplication by elements of
the span commute with the trace projector. This includes
both generic group actions on the complex moving system
and the two overgroup actions in the coefficient field.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) (K : Type*) [Field K] [CharZero K]

theorem range_decodeField_mul {T U : Square K r}
    (ht : T ∈ (B.decodeField K).range) (hu : U ∈ (B.decodeField K).range) :
    T * U ∈ (B.decodeField K).range := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  let σ : V.monodromyGroup z →* Square K r := (Int.castRingHom K).mapMatrix.toMonoidHom.comp R
  have he : (B.decodeField K).range = (matrixSpan σ).toSubmodule := by
    rw [matrixSpan_eq, B.range_decodeField K R hR]
    rfl
  rw [he] at ht hu ⊢
  exact (matrixSpan σ).mul_mem ht hu

theorem traceProject_sandwich {L P : Square K r}
    (hl : L ∈ (B.decodeField K).range) (hp : P ∈ (B.decodeField K).range) (T : Square K r) :
    B.traceProject K (P * T * L) = P * B.traceProject K T * L := by
  refine B.traceProject_unique K (B.range_decodeField_mul K (B.range_decodeField_mul K hp (B.traceProject_mem K T)) hl) ?_
  intro U hu
  have he (A : Square K r) : (P * A * L * U).trace = (A * (L * U * P)).trace := by
    rw [mul_assoc P A, mul_assoc P, Matrix.trace_mul_comm P]
    simp only [mul_assoc]
  rw [he, he, B.traceProject_eq K _ (B.range_decodeField_mul K (B.range_decodeField_mul K hl hu) hp)]

theorem range_decodeField_complex : (B.decodeField ℂ).range = V.loopSpan z := by
  refine le_antisymm ?_ (fun _ h => ⟨_,B.decodeField_complex h⟩)
  rintro _ ⟨x,rfl⟩
  obtain ⟨T,ht,rfl⟩ := B.encode_surj x
  rwa [← B.encodeField_complex, B.decodeField_complex ht]

theorem traceProject_generic (h : V.FullMonodromyLie hs z) {P L : Mat r}
    (hp : P ∈ V.genericGroup z) (hl : L ∈ V.genericGroup z) (T : Mat r) :
    B.traceProject ℂ (P * T * L) = P * B.traceProject ℂ T * L := by
  apply B.traceProject_sandwich
  · rw [B.range_decodeField_complex]
    exact h.generic_mem_span hl
  rw [B.range_decodeField_complex]
  exact h.generic_mem_span hp

variable {K} {Γ : Type*} [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g))

include hR he hz in
theorem traceProject_action (g h : Γ) (T : Square K r) :
    B.traceProject K (ρ h * T * ρ g⁻¹) = ρ h * B.traceProject K T * ρ g⁻¹ := by
  have ha (a : Γ) : ρ a ∈ (B.decodeField K).range := by
    rw [B.range_decodeField K R hR, ← he]
    exact closure_mem_span (hz a)
  exact B.traceProject_sandwich K (ha _) (ha _) T

end ZilberPink.Coordinates.Variation.SquareSpan
