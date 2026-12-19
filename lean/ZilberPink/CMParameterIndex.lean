import ZilberPink.CMSeparateParameters
import ZilberPink.CMConjugacy
import ZilberPink.LegendreAlgebraicity

/-!
# Galois conjugates of a Legendre parameter and a discriminant cutoff
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open CM

/-- Only used at exceptional parameters. The proof needs no
invariance of the chosen index under automorphisms. -/
def discIndex (x : ℂ) : ℕ := sInf {m : ℕ | x ∈ parameterPoints m}

theorem mem_discIndex {x : ℂ} (hx : x ∈ exceptional) : x ∈ parameterPoints (discIndex x) := by
  obtain ⟨m,_,h⟩ := exists_parameterPoints hx
  exact Nat.sInf_mem (show {n | x ∈ parameterPoints n}.Nonempty from ⟨m,h⟩)

theorem finite_discIndex (N : ℕ) : {x ∈ exceptional | discIndex x ≤ N}.Finite := by
  have hf := (finite_Iic N).biUnion fun m _ => finite_parameters m
  exact hf.subset fun _ h => mem_iUnion₂.mpr ⟨_,h.2,mem_discIndex h.1⟩

theorem map_jInvariant (σ : ℂ ≃+* ℂ) (x : ℂ) : σ (jInvariant x) = jInvariant (σ x) := by
  simp only [jInvariant,map_div₀,map_mul,map_ofNat,map_pow,map_add,map_sub,map_one]

theorem conjugate_dominant {x : ℂ} (hx : x ∈ exceptional) :
    ∃ σ : ℂ ≃+* ℂ, jInvariant (σ x) = Delta.J (CM.principal (discIndex x)) + 768 := by
  obtain ⟨σ,hσ⟩ := Delta.conjugate_principal (mem_discIndex hx).2
  refine ⟨σ,?_⟩
  rw [← map_jInvariant,← Delta.J_patch _ (Patch.covers hx.1 hx.2.1),map_add,map_ofNat,hσ]

theorem finite_conjugates {x : ℂ} (h : IsAlgebraic ℚ x) :
    (range fun σ : ℂ ≃+* ℂ => σ x).Finite := by
  obtain ⟨p,hp,hx⟩ := h
  apply (Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) hp)).subset
  rintro _ ⟨σ,rfl⟩
  change (p.map (algebraMap ℚ ℂ)).eval (σ x) = 0
  rw [Polynomial.eval_map]
  change Polynomial.aeval (σ x) p = 0
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom x p).trans (by rw [hx,map_zero])
end
end ZilberPink.Legendre
