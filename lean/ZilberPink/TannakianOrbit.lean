import ZilberPink.TannakianTrace
import ZilberPink.TannakianCoefficients
import ZilberPink.AOMatrixOrbit

/-!
# Passing finite trace orbits to representations with polynomial characters
-/

namespace ZilberPink.Tannakian

open Arithmetic Set
noncomputable section

variable {G H K B : Type} [Group G] [Group H] [Field K] {r s : ℕ}

theorem entry_comp (ρ : G →* Square K r) (e : H →* G) (i : Index r) :
    entry (ρ.comp e) i = entry ρ i ∘ e := by
  funext g
  simp only [entry,MonoidHom.comp_apply,Function.comp_apply,apply_ite e,map_inv]

variable [CharZero K]

theorem matrix_factor {ρ τ : G →* Square K r}
    (hr : TraceSeparates ρ) (ht : TraceSeparates τ) (h : matrixTrace ρ = matrixTrace τ) :
    ∃ P Q : Square K r, ∀ g, τ g = P * ρ g * Q := by
  haveI := hr.semisimple
  haveI := ht.semisimple
  have he : repTrace (matrixRep ρ) = repTrace (matrixRep τ) := by rw [repTrace_matrix,repTrace_matrix,h]
  obtain ⟨v,hv⟩ := exists_intertwiner_of_trace (matrixRep ρ) (matrixRep τ) (congrFun he)
  refine ⟨LinearMap.toMatrix' v.toLinearMap,LinearMap.toMatrix' v.symm.toLinearMap,fun g => ?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simp only [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  change (matrixRep τ) g x = v ((matrixRep ρ) g (v.symm x))
  rw [hv,v.apply_symm_apply]

theorem fg_orbit_entry (α : B → MulAut G) (ρ : G →* Square K r) (hr : TraceSeparates ρ)
    (h : (traceOrbit α (matrixTrace ρ)).Finite) (i : Index r) :
    (Submodule.span K (traceOrbit α (entry ρ i))).FG := by
  let T := traceOrbit α (matrixTrace ρ)
  haveI : Finite T := h.to_subtype
  let τ := fun b => ρ.comp (α b).toMonoidHom
  choose a ha using fun j : T => j.property
  let f := fun j : T × Index r => entry (τ (a j.1)) j.2
  let W := Submodule.span K (range f)
  have hW : W.FG := Submodule.fg_span (finite_range f)
  refine hW.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨b,rfl⟩
  let j : T := ⟨matrixTrace (τ b),mem_range_self b⟩
  obtain ⟨P,Q,hQ⟩ := matrix_factor (separates_comp hr (α (a j))) (separates_comp hr (α b)) (ha j)
  change entry ρ i ∘ (α b).toMonoidHom ∈ W
  rw [← entry_comp]
  let X := fun g => τ (a j) (if i.1 then g else g⁻¹)
  have hX (k l : Fin r) : (fun g => X g k l) ∈ W :=
    Submodule.subset_span (mem_range_self (j,(i.1,k,l)))
  have he : entry (τ b) i = fun g => (P * X g * Q) i.2.1 i.2.2 :=
    funext fun g => congrArg (fun A : Square K r => A i.2.1 i.2.2) (hQ _)
  rw [he]
  exact sandwich_mem W X hX P Q _ _

theorem finite_traceOrbit_of_coefficients (α : B → MulAut G) (ρ : G →* Square K r)
    (τ : G →* Square K s) (hr : TraceSeparates ρ) (ht : TraceSeparates τ)
    (h : (traceOrbit α (matrixTrace ρ)).Finite) (hf : matrixTrace τ ∈ coefficients ρ) :
    (traceOrbit α (matrixTrace τ)).Finite := by
  refine (finite_traceOrbit_iff_fg α τ ht).mpr (fg_orbit_adjoin α ?_ hf)
  rintro _ ⟨i,rfl⟩
  exact fg_orbit_entry α ρ hr h i

end
end ZilberPink.Tannakian
