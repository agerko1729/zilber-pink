import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# A field embedding for polynomial identities

This is an abstract embedding. It carries no assertion
about the topology or absolute value of the fields.
-/

namespace ZilberPink

open Set Cardinal Filter
open scoped Topology

private theorem embed_of_basis {F K L ι : Type} [Field F] [Field K] [Field L] [IsAlgClosed L]
    [Algebra F K] [Algebra F L] {a : ι → K} {b : ι → L}
    (hs : IsTranscendenceBasis F a) (hb : AlgebraicIndependent F b) : Nonempty (K →+* L) := by
  let A := IntermediateField.adjoin F (range a)
  let B := IntermediateField.adjoin F (range b)
  let e : A ≃+* B := hs.1.aevalEquivField.toRingEquiv.symm.trans hb.aevalEquivField.toRingEquiv
  letI : Algebra.IsAlgebraic A K := hs.isAlgebraic_field
  letI : Algebra A L := (B.val.toRingHom.comp e.toRingHom).toAlgebra
  exact ⟨(IsAlgClosed.lift : K →ₐ[A] L).toRingHom⟩

theorem complex_embedding (K : Type) [Field K] [CharZero K] (hk : #K ≤ #ℂ) : Nonempty (K →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : #ℂ = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨j⟩ := (Cardinal.le_def s t).mp ((mk_subtype_le _).trans (hk.trans_eq hc) : #s ≤ #t)
  let b := fun i : s => (j i).val
  have hb : AlgebraicIndependent ℚ b := ht.1.comp j j.injective
  exact embed_of_basis hs hb

theorem padic_complex_embedding (p : ℕ) [Fact p.Prime] : Nonempty (ℚ_[p] →+* ℂ) := by
  have h (x : ℚ_[p]) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n:ℚ_[p])) atTop (𝓝 x) := by
    obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp (Padic.denseRange_ratCast p x)
    choose a ha using hb
    exact ⟨a,by simpa only [ha] using ht⟩
  choose a ha using h
  have hi : Function.Injective a := fun x y he =>
    tendsto_nhds_unique (ha x) (by rw [he]; exact ha y)
  apply complex_embedding
  calc
    _ ≤ #(ℕ → ℚ) := mk_le_of_injective hi
    _ = #ℂ := by simp [mk_complex,aleph0_power_aleph0]

end ZilberPink
