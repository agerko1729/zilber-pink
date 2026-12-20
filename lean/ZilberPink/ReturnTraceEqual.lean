import ZilberPink.ReturnTraceSpan
import ZilberPink.Energy.Words

/-!
# Equal characters in a semisimple span

The comparison representation need not be assumed
semisimple. Containment in the first span suffices.
-/

namespace ZilberPink.Arithmetic

open Matrix Set
noncomputable section

variable {r : ℕ} {G : Type} [Group G]
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "V" => Fin r → ℂ
variable (ρ τ : G →* Matrix (Fin r) (Fin r) ℂ) [(matrixRep ρ).IsSemisimpleRepresentation]

theorem matrix_span_eq_of_trace (he : ∀ g, (ρ g).trace = (τ g).trace)
    (hl : Submodule.span ℂ (range τ) ≤ Submodule.span ℂ (range ρ)) :
    Submodule.span ℂ (range τ) = Submodule.span ℂ (range ρ) := by
  let f := fun g => (ρ g,τ g)
  let U := Submodule.span ℂ (range f)
  let P := (LinearMap.fst ℂ M M).comp U.subtype
  let Q := (LinearMap.snd ℂ M M).comp U.subtype
  have hf (R : M × M →ₗ[ℂ] M) : (R.comp U.subtype).range = Submodule.span ℂ (range (R ∘ f)) := by
    rw [LinearMap.range_comp,Submodule.range_subtype,show U = _ from rfl,Submodule.map_span,range_comp]
  have hp : P.range = Submodule.span ℂ (range ρ) := hf _
  have hq : Q.range = Submodule.span ℂ (range τ) := hf _
  have ht (v : M × M) (hv : v ∈ U) (g : G) :
      (v.1 * ρ g).trace = (v.2 * τ g).trace := by
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨k,rfl⟩ := h; simpa only [f,map_mul] using he (k*g)
    | zero => simp
    | add _ _ _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,add_mul,Matrix.trace_add,ha,hb]
    | smul _ _ _ ha => simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,Matrix.trace_smul,ha]
  have hi : Q.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    have hk : v.val.2 = 0 := hv
    have h₁ : v.val.1 = 0 := by
      refine matrix_trace_separates ρ (hp ▸ (show v.val.1 ∈ P.range from ⟨v,rfl⟩)) fun g => ?_
      rw [ht _ v.property g,hk,zero_mul,Matrix.trace_zero]
    exact Subtype.ext (Prod.ext h₁ hk)
  apply Submodule.eq_of_le_of_finrank_le hl
  rw [← hp,← hq,LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hi)]
  exact P.finrank_range_le

theorem matrix_match_of_trace (he : ∀ g, (ρ g).trace = (τ g).trace)
    (hl : Submodule.span ℂ (range τ) ≤ Submodule.span ℂ (range ρ)) :
    ∃ H : M, H.det ≠ 0 ∧ ∀ g, τ g * H = H * ρ g := by
  have h := matrix_span_eq_of_trace ρ τ he hl
  have h' : spanAlgebra (matrixRep τ) = spanAlgebra (matrixRep ρ) := by
    apply Subalgebra.toSubmodule_injective
    rw [spanAlgebra_eq,spanAlgebra_eq]
    let k : M →ₗ[ℂ] Module.End ℂ V := Matrix.toLinAlgEquiv'.toLinearMap
    change Submodule.span ℂ (range (k ∘ τ)) = Submodule.span ℂ (range (k ∘ ρ))
    rw [range_comp,range_comp,← Submodule.map_span,← Submodule.map_span,h]
  haveI : (matrixRep τ).IsSemisimpleRepresentation := by
    apply (semisimple_spanAlgebra_iff _).mpr
    rw [h']
    exact semisimple_spanAlgebra _
  obtain ⟨e,hk⟩ := exists_intertwiner_of_trace (matrixRep ρ) (matrixRep τ)
    (fun u => (Matrix.trace_toLin'_eq _).trans ((he u).trans (Matrix.trace_toLin'_eq _).symm))
  let H := LinearMap.toMatrix' e.toLinearMap
  have hu (v : V) : H.mulVec v = e v := LinearMap.toMatrix'_mulVec _ v
  have hi : Function.Injective H.mulVec := fun _ _ h => e.injective (by simpa only [hu] using h)
  refine ⟨H,((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero,fun g => ?_⟩
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,hu,hu]
  exact (hk g v).symm

end
end ZilberPink.Arithmetic
