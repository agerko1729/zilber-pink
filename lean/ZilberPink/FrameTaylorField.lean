import ZilberPink.QTData
import ZilberPink.OJColumn

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

abbrev FieldOfConstants := IntermediateField ℚ ℂ

def integers (L : FieldOfConstants) : Subring ℂ :=
  L.toSubalgebra.toSubring ⊓ (integralClosure ℤ ℂ).toSubring

theorem integers_iff {L : FieldOfConstants} {a : ℂ} : a ∈ integers L ↔ a ∈ L ∧ IsIntegral ℤ a := Iff.rfl

theorem integers_mono {L J : FieldOfConstants} (hL : L ≤ J) : integers L ≤ integers J :=
  fun _ h => ⟨hL h.1,h.2⟩

theorem finite_constants (s : Finset ℂ) (hs : ∀ a ∈ s, IsAlgebraic ℚ a) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧
      ∀ a ∈ s, (N:ℂ)*a ∈ integers L := by
  obtain ⟨L,hL,N,B,hN,_,h⟩ := Separation.clear_finite s hs
  refine ⟨L,N,hL,hN,fun a ha => ?_⟩
  obtain ⟨x,rfl,hx,_⟩ := h a ha
  refine ⟨L.mul_mem (L.natCast_mem N) x.property,?_⟩
  change IsIntegral ℤ ((N:ℂ)*(x:ℂ))
  simpa only [map_mul,map_natCast,IntermediateField.algebraMap_apply] using map_isIntegral_int (algebraMap L ℂ) hx

/-- All Taylor coefficients lie in a fixed number field, with a
uniform exponential denominator. -/
def IntegralAt (L : FieldOfConstants) (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ j : ℕ, (N:ℂ)^(j+1) * coeff f j ∈ integers L

def Eisenstein (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ IntegralAt L N f

namespace IntegralAt
variable {L J : FieldOfConstants} {N M : ℕ} {f : ℂ → ℂ}

theorem mono (hf : IntegralAt L N f) (hL : L ≤ J) (hd : N ∣ M) : IntegralAt J M f := by
  obtain ⟨t,rfl⟩ := hd
  intro j
  rw [Nat.cast_mul,mul_pow,mul_comm ((N:ℂ)^_),mul_assoc]
  exact (integers J).mul_mem ((integers J).pow_mem (natCast_mem _ _) _) (integers_mono hL (hf j))

theorem field (hf : IntegralAt L N f) (hn : 0 < N) (j : ℕ) : coeff f j ∈ L := by
  have he := L.div_mem (hf j).1 (L.toSubalgebra.pow_mem (L.natCast_mem N) (j+1))
  simpa [hn.ne'] using he

end IntegralAt

/-- Uniformity for any finite choice of functions and lifts. -/
theorem simultaneous {I : Type} [Finite I] {u : I → ℂ → ℂ} (h : ∀ i, Eisenstein (u i)) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ ∀ i, IntegralAt L N (u i) := by
  classical
  letI := Fintype.ofFinite I
  have he (s : Finset I) :
      ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ ∀ i ∈ s, IntegralAt L N (u i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥,1,NumberField.of_module_finite ℚ _,by decide,by simp⟩
    | insert i s hi ih =>
      obtain ⟨L,N,hL,hN,hf⟩ := (h i).2
      obtain ⟨J,M,hJ,hM,hg⟩ := ih
      haveI := hL
      haveI := hJ
      refine ⟨L ⊔ J,N*M,NumberField.of_module_finite ℚ _,Nat.mul_pos hN hM,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hf.mono le_sup_left (dvd_mul_right ..)
      exact (hg j hj).mono le_sup_right (dvd_mul_left ..)
  obtain ⟨L,N,hL,hN,hu⟩ := he Finset.univ
  exact ⟨L,N,hL,hN,fun i => hu i (Finset.mem_univ i)⟩

end
end ZilberPink.FrameTaylor
