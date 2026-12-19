import ZilberPink.ATTest
import ZilberPink.MLTraceField
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The span algebra in matrix coordinates

The tangent tests on the span agree with those on the
ambient matrices by extension of linear functionals.
The matrix trace gives the character and pairing.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K Γ : Type*} [Field K] [Group Γ] {r : ℕ} {N : Subgroup Γ} (σ : N →* Square K r)

def matrixSpan : Subalgebra K (Square K r) := Algebra.adjoin K (range σ)

theorem matrixSpan_eq : (matrixSpan σ).toSubmodule = Submodule.span K (range σ) := by
  change (Algebra.adjoin K (MonoidHom.mrange σ : Set (Square K r))).toSubmodule = _
  rw [Algebra.adjoin_eq_span, (MonoidHom.mrange σ).closure_eq]
  rfl

def matrixSpanRep : N →* matrixSpan σ where
  toFun n := ⟨σ n, Algebra.subset_adjoin (mem_range_self n)⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' x y := Subtype.ext (map_mul σ x y)

theorem matrixSpanRep_spans : Submodule.span K (range (matrixSpanRep σ)) = ⊤ := by
  let j := (matrixSpan σ).val.toLinearMap
  have he : j '' range (matrixSpanRep σ) = range σ := (range_comp j (matrixSpanRep σ)).symm
  have hh : (Submodule.span K (range (matrixSpanRep σ))).map j = (matrixSpan σ).toSubmodule := by
    rw [Submodule.map_span, he, matrixSpan_eq]
  refine top_unique fun x _ => ?_
  have hx : x.val ∈ (Submodule.span K (range (matrixSpanRep σ))).map j := by
    rw [hh]
    exact x.property
  obtain ⟨y, hy, he⟩ := hx
  exact (show y = x from Subtype.ext he) ▸ hy

theorem tangent_iff_spanRep (A : matrixSpan σ) :
    Tangent K (range (matrixSpanRep σ)) A ↔ Tangent K (range σ) A.val := by
  let j := (matrixSpan σ).val.toLinearMap
  constructor
  · intro h d v p hp
    refine h d (fun i => (v i).comp j) p ?_
    rintro _ ⟨n, rfl⟩
    exact hp _ (mem_range_self n)
  intro h d v p hp
  obtain ⟨f, hf⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have he (B : matrixSpan σ) : f B.val = B := LinearMap.congr_fun hf B
  have one : f 1 = 1 := he 1
  have hσ (n : N) : f (σ n) = matrixSpanRep σ n := he (matrixSpanRep σ n)
  have hh : Vanishes (range σ) (fun i => (v i).comp f) p := by
    rintro _ ⟨n, rfl⟩
    simpa only [LinearMap.comp_apply, hσ] using hp _ (mem_range_self n)
  simpa only [LinearMap.comp_apply, he, one] using h d _ p hh

def nativeTraceData [N.Normal] (h : TraceSeparates σ)
    (hi : ∀ (g : Γ) (n : N), (σ (conj N g n)).trace = (σ n).trace) :
    TraceData K N (matrixSpan σ) where
  ρ := matrixSpanRep σ
  tr := (Matrix.traceLinearMap (Fin r) K K).comp (matrixSpan σ).val.toLinearMap
  spans := matrixSpanRep_spans σ
  nondegenerate := by
    intro A hA
    apply Subtype.ext
    refine h A.val ?_ (fun n => hA (matrixSpanRep σ n))
    rw [← matrixSpan_eq]
    exact A.property
  invariant := hi

end ZilberPink.Arithmetic
