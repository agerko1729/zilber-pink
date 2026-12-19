import ZilberPink.AVSEquiv

/-!
# A trace-orthogonal projector onto the Betti square

The trace pairing on the geometric span is nondegenerate.
The projector onto this span is defined by preserving all
pairings with its elements.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) (K : Type*) [Field K] [CharZero K]

private noncomputable def tracePair : Square K r →ₗ[K] Module.Dual K (Fin B.s → K) :=
  LinearMap.mk₂ K (fun T x => (T * B.decodeField K x).trace)
    (by intros; simp only [add_mul, Matrix.trace_add])
    (by intros; simp only [smul_mul_assoc, Matrix.trace_smul])
    (by intros; simp only [map_add, mul_add, Matrix.trace_add])
    (by intros; simp only [map_smul, mul_smul_comm, Matrix.trace_smul])

private theorem tracePair_bijective : Function.Bijective ((tracePair B K).comp (B.decodeField K)) := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  have hi : Function.Injective ((tracePair B K).comp (B.decodeField K)) := by
    refine LinearMap.ker_eq_bot.mp (bot_unique fun x hx => ?_)
    have ht : B.decodeField K x = 0 := by
      apply V.integral_monodromy_trace_field hs z K R hR
      · rw [← B.range_decodeField K R hR]
        exact ⟨x,rfl⟩
      intro j
      have hj : (R j).map (Int.castRingHom K) ∈ (B.decodeField K).range := by
        rw [B.range_decodeField K R hR]
        exact Submodule.subset_span (mem_range_self j)
      obtain ⟨y,hy⟩ := hj
      dsimp only
      rw [← hy]
      exact LinearMap.congr_fun hx y
    change x = 0
    rw [← B.encodeField_decodeField K R hR x, ht, map_zero]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hi⟩

private noncomputable def traceDuality : (Fin B.s → K) ≃ₗ[K] Module.Dual K (Fin B.s → K) :=
  LinearEquiv.ofBijective _ (tracePair_bijective B K)

noncomputable def traceProject : Square K r →ₗ[K] Square K r :=
  (B.decodeField K).comp ((traceDuality B K).symm.toLinearMap.comp (tracePair B K))

theorem traceProject_mem (T : Square K r) : B.traceProject K T ∈ (B.decodeField K).range :=
  ⟨_,rfl⟩

theorem traceProject_eq (T : Square K r) {U : Square K r} (h : U ∈ (B.decodeField K).range) :
    (B.traceProject K T * U).trace = (T * U).trace := by
  obtain ⟨x,rfl⟩ := h
  exact LinearMap.congr_fun ((traceDuality B K).apply_symm_apply (tracePair B K T)) x

theorem traceProject_unique {T S : Square K r} (h : S ∈ (B.decodeField K).range)
    (he : ∀ U ∈ (B.decodeField K).range, (S * U).trace = (T * U).trace) :
    B.traceProject K T = S := by
  obtain ⟨x,rfl⟩ := h
  apply congrArg (B.decodeField K)
  apply (traceDuality B K).injective
  change traceDuality B K ((traceDuality B K).symm (tracePair B K T)) = _
  rw [(traceDuality B K).apply_symm_apply]
  exact LinearMap.ext fun y => (he _ ⟨y,rfl⟩).symm

theorem traceProject_self {T : Square K r} (h : T ∈ (B.decodeField K).range) :
    B.traceProject K T = T := B.traceProject_unique K h fun _ _ => rfl

theorem traceProject_idempotent (T : Square K r) : B.traceProject K (B.traceProject K T) = B.traceProject K T :=
  B.traceProject_self K (B.traceProject_mem K T)

theorem range_traceProject : (B.traceProject K).range = (B.decodeField K).range := by
  refine le_antisymm ?_ (fun T h => ⟨T,B.traceProject_self K h⟩)
  rintro _ ⟨T,rfl⟩
  exact B.traceProject_mem K T

end ZilberPink.Coordinates.Variation.SquareSpan
