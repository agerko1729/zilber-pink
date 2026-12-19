import ZilberPink.DiskLiftIntegral
import ZilberPink.DiskMeasureRealization

/-!
# Mass of a prescribed sheet with a prescribed embedding of the constants

If every generic point in the support has a marked lift, its weighted mass
in the extension is at least the base moment divided by the full degree.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
variable {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]

namespace System

variable {P : Distribution n} (A : System P L) {q : ℕ} {U : Set (Vec n)}
    {E : CoeffField} (e : E →+* L) (y : Fin q → L) (T : Set (Vec q)) (C : Cutoff U)

def packet (i : Fin (Module.finrank (K n) L)) : Set (Vec n) :=
  {z | (∀ a : E, A.σ z i (e a) = a) ∧ A.σ z i ∘ y ∈ T}

def moment : ℝ :=
  (∫ z, ∑ i, (A.packet e y T i).indicator (fun t => C.f t) z ∂P.μ) / Module.finrank (K n) L

theorem measurable_packet [NumberField E] (hT : MeasurableSet T) (i : Fin (Module.finrank (K n) L)) :
    MeasurableSet (A.packet e y T i) := by
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have h : Measurable (fun z => ∀ a : E, A.σ z i (e a) = (a : ℂ)) :=
    Measurable.forall fun b => (A.measurable_at i (e b)).eq_const _
  exact h.setOf.inter (hT.preimage (measurable_pi_lambda _ fun j => A.measurable_at i (y j)))

variable [FiniteDimensional (K n) L]

theorem moment_lower [NumberField E] (hT : MeasurableSet T)
    (hl : ∀ z ∈ U, ∀ φ : K n →+* ℂ, (∀ p, φ (incl n p) = MvPolynomial.eval z (cast n p)) →
      ∃ σ : L →+* ℂ, (∀ b, σ (algebraMap (K n) L b) = φ b) ∧ (∀ b, σ (e b) = (b:ℂ)) ∧ σ ∘ y ∈ T) :
    (∫ z, C.f z ∂P.μ) / Module.finrank (K n) L ≤ A.moment e y T C := by
  have hc : Integrable C.f P.μ := Integrable.of_bound C.f.continuous.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (C.bound z).1]
    exact (C.bound z).2)
  refine div_le_div_of_nonneg_right (integral_mono_ae hc
    (integrable_finsetSum _ (fun i _ => hc.indicator (A.measurable_packet e y T hT i))) ?_) (Nat.cast_nonneg _)
  filter_upwards [A.above,arch_ae P] with z hz hg
  have h₀ (i) : 0 ≤ (A.packet e y T i).indicator (fun t => C.f t) z :=
    Set.indicator_nonneg (fun t _ => (C.bound t).1) _
  by_cases he : C.f z = 0
  · rw [he]
    exact Finset.sum_nonneg fun i _ => h₀ i
  obtain ⟨φ,a,hφ,ha⟩ := hz
  obtain ⟨ψ,hψ,hg⟩ := hg
  have hφ' (p) := (hφ (incl n p)).trans ((hψ _).symm.trans (hg p))
  obtain ⟨σ,hs,hb,hy⟩ := hl z (C.mem he) φ hφ'
  obtain ⟨i,hi⟩ := a.covers σ hs
  have h : z ∈ A.packet e y T i := by
    change (∀ b, A.σ z i (e b) = (b:ℂ)) ∧ A.σ z i ∘ y ∈ T
    rw [← funext (ha i),hi]
    exact ⟨hb,hy⟩
  have hh := Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i)
  rwa [Set.indicator_of_mem h] at hh

end System

end FieldCover
end
end ZilberPink.Precision.DiskMoments
