import ZilberPink.AVSProjector

/-!
# One rational projector in all coefficient fields

Integral loop matrices test the characterizing trace
identities. The projector therefore commutes with
coefficient extension from the rationals.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K L : Type*} [Field K] [Field L] (f : K →+* L)

theorem decodeField_map (x : Fin B.s → K) : B.decodeField L (f ∘ x) = (B.decodeField K x).map f := by
  ext i j
  let k := Segre.index (Fin.natAdd r i) (Fin.castAdd r j)
  change ∑ u, (B.E.entry k u : L) * f (x u) = f (∑ u, (B.E.entry k u : K) * x u)
  simp only [map_sum, map_mul, map_intCast]

variable [CharZero K] [CharZero L]

theorem traceProject_map (T : Square K r) :
    B.traceProject L (T.map f) = (B.traceProject K T).map f := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  apply B.traceProject_unique
  · obtain ⟨x,hx⟩ := B.traceProject_mem K T
    exact ⟨f ∘ x, (B.decodeField_map f x).trans (congrArg (fun t => t.map f) hx)⟩
  rw [B.range_decodeField L R hR]
  intro U hu
  induction hu using Submodule.span_induction with
  | mem U hu =>
    obtain ⟨j,rfl⟩ := hu
    have hj : (R j).map (Int.castRingHom K) ∈ (B.decodeField K).range := by
      rw [B.range_decodeField K R hR]
      exact Submodule.subset_span (mem_range_self j)
    have hc : (R j).map (Int.castRingHom L) = ((R j).map (Int.castRingHom K)).map f := by
      ext i k
      exact (map_intCast f _).symm
    change (_ * (R j).map (Int.castRingHom L)).trace = (_ * (R j).map (Int.castRingHom L)).trace
    rw [hc, ← Matrix.map_mul, ← Matrix.map_mul]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum] using congrArg f (B.traceProject_eq K T hj)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [mul_add, Matrix.trace_add, ha, hb]
  | smul _ _ _ ha => simp only [mul_smul_comm, Matrix.trace_smul, ha]

theorem traceProject_rational (T : Square ℚ r) :
    B.traceProject K (T.map (algebraMap ℚ K)) = (B.traceProject ℚ T).map (algebraMap ℚ K) :=
  B.traceProject_map (algebraMap ℚ K) T

end ZilberPink.Coordinates.Variation.SquareSpan
