import ZilberPink.YYReplica
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite lists of mean error tests

The test errors may be taken as the sum of the absolute errors of a
pair of packets. At fixed scale all replicas use the same sample space.
-/

namespace ZilberPink.Transport.Replica
open Filter MeasureTheory Topology
noncomputable section

/-- Countably many tests indexed by `j`, applied at replicas indexed by
`n` and cloud indices `b`. Each error is measured in signal units. -/
structure Trials (B : Type*) where
  Ω : B → Type
  measurableSpace : ∀ b, MeasurableSpace (Ω b)
  μ : ∀ b, Measure (Ω b)
  prob : ∀ b, IsProbabilityMeasure (μ b)
  error : ℕ → ℕ → ∀ b, Ω b → ℝ
  nonneg : ∀ j n b x, 0 ≤ error j n b x
  measurable : ∀ j n b, Measurable (error j n b)
  integrable : ∀ j n b, Integrable (error j n b) (μ b)

attribute [instance] Trials.measurableSpace Trials.prob

namespace Trials
variable {B : Type*} (P : Trials B)

def mean (j n : ℕ) (b : B) : ℝ := ∫ x, P.error j n b x ∂P.μ b

/-- Using a bound on the sum makes every individual error small. -/
def successes (a n : ℕ) : Event P.Ω :=
  fun b => {x | ∑ j ∈ Finset.range a, P.error j n b x < 1 / ((a : ℝ)+1)}

theorem measurable_successes (a n : ℕ) (b : B) : MeasurableSet (P.successes a n b) :=
  measurableSet_lt (Finset.measurable_sum _ (fun j _ => P.measurable j n b)) measurable_const

theorem mass_successes {a n : ℕ} {b : B}
    (h : ∀ j < a, P.mean j n b ≤ 1 / (2 * ((a : ℝ) + 1)^2)) :
    (1 : ℝ)/2 ≤ (P.μ b).real (P.successes a n b) := by
  let f := fun x => ∑ j ∈ Finset.range a, P.error j n b x
  let d := 1 / ((a : ℝ) + 1)
  have hd : 0 < d := by positivity
  have hf : 0 ≤ᵐ[P.μ b] f :=
    Eventually.of_forall fun x => Finset.sum_nonneg (fun j _ => P.nonneg j n b x)
  have hi : Integrable f (P.μ b) :=
    integrable_finsetSum _ (fun j _ => P.integrable j n b)
  have hu : (∫ x, f x ∂P.μ b) ≤ d / 2 := by
    dsimp only [f]
    rw [integral_finsetSum _ (fun j _ => P.integrable j n b)]
    calc
      _ ≤ ∑ _ ∈ Finset.range a, 1 / (2 * ((a : ℝ)+1)^2) :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
      _ = a / (2 * ((a : ℝ)+1)^2) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        unfold d
        field_simp
        linarith
  have eq : {x | d ≤ f x} = (P.successes a n b)ᶜ := by
    ext x
    change d ≤ f x ↔ ¬ f x < d
    exact not_lt.symm
  have hb := (mul_meas_ge_le_integral_of_nonneg hf hi d).trans hu
  rw [eq] at hb
  have he := measureReal_add_measureReal_compl (μ := P.μ b) (P.measurable_successes a n b)
  rw [probReal_univ] at he
  have hc : (P.μ b).real (P.successes a n b)ᶜ ≤ 1/2 :=
    le_of_mul_le_mul_left (by linarith only [hb]) hd
  linarith only [he, hc]

theorem error_lt {a n j : ℕ} (hj : j < a) {b : B} {x : P.Ω b}
    (hx : x ∈ P.successes a n b) : P.error j n b x < 1 / ((a : ℝ)+1) :=
  (Finset.single_le_sum (fun i _ => P.nonneg i n b x) (Finset.mem_range.mpr hj)).trans_lt hx

end Trials

variable {I B : Type*} {P : I → Trials B} {l : Filter I} {u : Ultrafilter B}

/-- The cloud index threshold may depend on the replica and scale.
The scale threshold is uniform in the replica. -/
def SmallMeans (l : Filter I) (u : Ultrafilter B) (P : I → Trials B) : Prop :=
  ∀ j ε, 0 < ε → ∀ᶠ i in l, ∀ n, ∀ᶠ b in (u : Filter B), (P i).mean j n b ≤ ε

theorem SmallMeans.recurrent (h : SmallMeans l u P) (a : ℕ) :
    ∀ᶠ i in l, Recurrent (P i).μ u ((P i).successes a) := by
  let d := 1 / (2 * ((a : ℝ)+1)^2)
  have hd : 0 < d := by positivity
  filter_upwards [(eventually_all_finset (Finset.range a)).mpr (fun j _ => h j d hd)] with i hi
  refine ⟨1/2, by norm_num, (Eventually.of_forall fun n => ?_).frequently⟩
  filter_upwards [(eventually_all_finset (Finset.range a)).mpr (fun j hj => hi j hj n)] with b hb
  exact (P i).mass_successes (fun j hj => hb j (Finset.mem_range.mpr hj))

end
end ZilberPink.Transport.Replica
