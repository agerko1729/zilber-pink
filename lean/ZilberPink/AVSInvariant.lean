import ZilberPink.AVSPolynomial
import ZilberPink.AVSLattice
import ZilberPink.ASSimple

/-!
# The cyclic vector and geometric constituents

The geometric matrices have the same linear span as
the two-sided extension. Every geometric invariant
subspace is therefore preserved by the extension.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g)) [N.Normal]
    (hr : ∀ a : N, ρ a = σ a)

include hr

theorem geometricAction_seed_cyclic :
    Submodule.span K (range fun g => (B.geometricAction R hR σ he ρ hz g).mulVec (fun i => (B.encodeInt 1 i : K))) = ⊤ := by
  let E := B.matrixSpanEquiv R hR σ he
  let U := Submodule.span K (range fun g => (B.geometricAction R hR σ he ρ hz g).mulVec (fun i => (B.encodeInt 1 i : K)))
  have hl : Submodule.span K (range (matrixSpanRep σ)) ≤ U.comap E.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    refine Submodule.subset_span ⟨fiberLift N 1 a, ?_⟩
    change (B.squareAction R hR σ he ρ hz (1,a)).mulVec (fun i => (B.encodeInt 1 i : K)) = E (matrixSpanRep σ a)
    rw [← B.encodeField_one]
    change (B.squareAction R hR σ he ρ hz (1,a)).mulVec (B.matrixSpanEquiv R hR σ he 1) = _
    rw [squareAction_intertwine]
    apply congrArg E
    apply Subtype.ext
    change ρ a * 1 * ρ 1⁻¹ = σ a
    rw [inv_one, map_one, mul_one, mul_one, hr]
  rw [matrixSpanRep_spans] at hl
  apply top_unique
  intro x _
  obtain ⟨T,rfl⟩ := E.surjective x
  exact hl Submodule.mem_top

theorem geometricAction_trace_separates : TraceSeparates (B.geometricAction R hR σ he ρ hz) := by
  obtain ⟨S,hS⟩ := B.sub.variation.exists_integral_monodromy_matrices ⟨z,z⟩
  exact (B.sub.variation.integral_monodromy_trace_field (M.smooth_segre M hs hs) ⟨z,z⟩ K S hS).of_span_eq
    (B.span_geometricAction R hR σ he ρ hz hr S hS)

theorem geometricAction_multiplicityFree (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ) :
    MultiplicityFree (matrixRep (B.geometricAction R hR σ he ρ hz)) := by
  obtain ⟨S,hS⟩ := B.sub.variation.exists_integral_monodromy_matrices ⟨z,z⟩
  haveI := (B.geometricAction_trace_separates R hR σ he ρ hz hr).semisimple
  apply matrix_multiplicityFree_of_commutant
  exact B.sub.variation.commutativeCommutant_field ⟨z,z⟩ B.commute _ S hS
    (B.loops_subset_geometricAction R hR σ he ρ hz hr S hS hl)

theorem squareAction_preserves (U : Submodule K (Fin B.s → K))
    (hU : ∀ g, MapsTo (B.geometricAction R hR σ he ρ hz g).mulVec U U) (g : Γ × Γ) :
    MapsTo (B.squareAction R hR σ he ρ hz g).mulVec U U := by
  intro x hx
  have h (T : Square K B.s) (ht : T ∈ Submodule.span K (range (B.geometricAction R hR σ he ρ hz))) :
      T.mulVec x ∈ U := by
    induction ht using Submodule.span_induction with
    | mem T h => obtain ⟨a,rfl⟩ := h; exact hU a hx
    | zero => simp
    | add _ _ _ _ ha hb => rw [Matrix.add_mulVec]; exact U.add_mem ha hb
    | smul c _ _ ha => rw [Matrix.smul_mulVec]; exact U.smul_mem c ha
  exact h _ (closure_mem_span (B.squareAction_inClosure R hR σ he ρ hz hr g))

end ZilberPink.Coordinates.Variation.SquareSpan
