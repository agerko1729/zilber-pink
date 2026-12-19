import ZilberPink.MLSmooth
import ZilberPink.MLTraceData

/-!
# Trace separation for loop matrices over other fields

The smooth-base complex result gives the trace criterion
for the same rational matrices in any characteristic-zero
field. It applies to any indexing of the loop image.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs

theorem monodromy_trace_field (K : Type*) [Field K] [CharZero K] {J : Type*}
    (R : J → Matrix (Fin r) (Fin r) ℚ)
    (hR : range (fun j => (R j).map (algebraMap ℚ ℂ)) = range (V.monodromyMatrices z)) :
    Arithmetic.TraceSeparates (fun j => (R j).map (algebraMap ℚ K)) := by
  apply Arithmetic.traceSeparates_change_field (F := ℂ)
  intro A ha ht
  rw [hR, V.range_monodromyMatrices z] at ha
  refine V.monodromy_trace_separates hs z ha fun e he => ?_
  obtain ⟨j, hj⟩ := hR.symm ▸ (show e.l ∈ range (V.monodromyMatrices z) from ⟨⟨e, he⟩, rfl⟩)
  exact hj ▸ ht j

theorem integral_monodromy_trace_field (K : Type*) [Field K] [CharZero K]
    (R : V.monodromyGroup z → Matrix (Fin r) (Fin r) ℤ)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) :
    Arithmetic.TraceSeparates (fun j => (R j).map (Int.castRingHom K)) := by
  let S := fun j => (R j).map (Int.castRingHom ℚ)
  have hc : (fun j => (S j).map (algebraMap ℚ ℂ)) = V.monodromyMatrices z := by
    funext j
    change _ = j.val.l
    rw [← hR j]
    ext a b
    simp [S]
  have hk : (fun j => (S j).map (algebraMap ℚ K)) = (fun j => (R j).map (Int.castRingHom K)) := by
    ext j a b
    simp [S]
  rw [← hk]
  exact V.monodromy_trace_field hs z K S (congrArg range hc)

omit hs [IrreducibleSpace X] in
theorem exists_integral_monodromy_matrices :
    ∃ R : V.monodromyGroup z →* Matrix (Fin r) (Fin r) ℤ,
      ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l := by
  have he (j : V.monodromyGroup z) : ∃ A : Matrix (Fin r) (Fin r) ℤ, A.map (Int.castRingHom ℂ) = j.val.l := by
    obtain ⟨γ, hγ⟩ := j.property
    choose A hA using (V.transportChange_integral γ).1
    exact ⟨A, (Matrix.ext hA).trans (congrArg RationalChange.l hγ)⟩
  choose R hR using he
  have hi : Function.Injective (fun A : Matrix (Fin r) (Fin r) ℤ => A.map (Int.castRingHom ℂ)) :=
    fun _ _ h => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  refine ⟨{ toFun := R, map_one' := ?_, map_mul' := ?_ }, hR⟩
  · apply hi
    change (R 1).map _ = (1 : Matrix (Fin r) (Fin r) ℤ).map _
    rw [hR, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  · intro a b
    apply hi
    change (R (a * b)).map _ = (R a * R b).map _
    rw [hR, Matrix.map_mul, hR, hR]
    rfl

/-- Given a dense realization of the integral loop image and
an invariant character, the arithmetic extension argument
has all its trace data over the given field. -/
noncomputable def monodromyTraceData {K Γ : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [Group Γ] {N : Subgroup Γ} [N.Normal] (σ : N →* Matrix (Fin r) (Fin r) K)
    (R : V.monodromyGroup z → Matrix (Fin r) (Fin r) ℤ)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K)))
    (hinv : ∀ (g : Γ) (n : N), (σ (Arithmetic.conj N g n)).trace = (σ n).trace) :
    Arithmetic.TraceData K N (Arithmetic.spanAlgebra (Arithmetic.matrixRep σ)) :=
  Arithmetic.TraceData.ofSeparatedMatrices σ ((V.integral_monodromy_trace_field hs z K R hR).of_dense hl hu) hinv

end ZilberPink.Coordinates.Variation
