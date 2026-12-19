import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Simultaneous successes without independence

At fixed scale the samples and all their events may depend on the
cloud index. A uniform lower probability bound on arbitrarily large
replica numbers persists, with a smaller bound, after imposing one
further success. The proof uses only finite unions and intersections.
-/

namespace ZilberPink.Transport.Replica
open Filter MeasureTheory
noncomputable section

variable {B : Type*} {Ω : B → Type*} [∀ b, MeasurableSpace (Ω b)]
  (μ : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (μ b)] (l : Ultrafilter B)

abbrev Event (Ω : B → Type*) := ∀ b, Set (Ω b)

/-- Infinitely many replica indices have an eventual uniform lower
probability bound. The cloud limit is taken at each fixed replica. -/
def Recurrent (A : ℕ → Event Ω) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, ∀ᶠ b in (l : Filter B), δ ≤ (μ b).real (A n b)

variable {μ l} {A : ℕ → Event Ω}

theorem Recurrent.overlap (h : Recurrent μ l A) (hm : ∀ n b, MeasurableSet (A n b)) (N : ℕ) :
    ∃ n ≥ N, Recurrent μ l (fun j b => A n b ∩ A j b) := by
  classical
  obtain ⟨δ,hδ,hfreq⟩ := h
  by_contra! hbad
  have hsmall (n : ℕ) (hn : N ≤ n) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ᶠ b in (l : Filter B), (μ b).real (A n b ∩ A j b) < ε := by
    have hd : ¬ ∃ᶠ j in atTop, ∀ᶠ b in (l : Filter B), ε ≤ (μ b).real (A n b ∩ A j b) :=
      fun hh => hbad n hn ⟨ε,hε,hh⟩
    filter_upwards [not_frequently.mp hd] with j hj
    exact ((not_eventually.mp hj).mono fun _ hh => lt_of_not_ge hh).eventually
  have hu (k : ℕ) : ∃ F : Finset ℕ, (∀ n ∈ F, N ≤ n) ∧
      ∀ᶠ b in (l : Filter B), (k : ℝ) * δ / 2 ≤ (μ b).real (⋃ n ∈ F, A n b) := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨F,hF,hi⟩ := ih
      let ε := δ / (2 * (F.card + 1))
      have hε : 0 < ε := by positivity
      have hc : (F.card : ℝ) * ε ≤ δ/2 := by
        have he : 2 * ((F.card : ℝ)+1) * ε = δ := by
          dsimp [ε]
          field_simp
        nlinarith only [he,hε]
      have hs := (eventually_all_finset F).mpr (fun n hn => hsmall n (hF n hn) hε)
      obtain ⟨j,hj,hN,he⟩ := (hfreq.and_eventually ((eventually_ge_atTop N).and hs)).exists
      refine ⟨insert j F, by simpa using And.intro hN hF, ?_⟩
      filter_upwards [hi,hj,(eventually_all_finset F).mpr he] with b hi' hj' hb
      let U := ⋃ n ∈ F, A n b
      have hcap : (μ b).real (U ∩ A j b) ≤ δ/2 := by
        calc
          _ = (μ b).real (⋃ n ∈ F, A n b ∩ A j b) := by simp only [U, Set.iUnion_inter]
          _ ≤ ∑ n ∈ F, (μ b).real (A n b ∩ A j b) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _ ∈ F, ε := Finset.sum_le_sum (fun n hn => (hb n hn).le)
          _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul] using hc
      have hadd := measureReal_union_add_inter (μ := μ b) (s := U) (hm j b)
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [Finset.set_biUnion_insert, Set.union_comm, Nat.cast_succ]
      change (_ + 1) * δ / 2 ≤ (μ b).real (U ∪ A j b)
      change _ ≤ (μ b).real U at hi'
      linarith only [hi', hj', hcap, hadd]
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  obtain ⟨F,_,hF⟩ := hu k
  obtain ⟨b,hb⟩ := hF.exists
  have h₁ := hb.trans measureReal_le_one
  have h₂ := (div_lt_iff₀ hδ).mp hk
  linarith only [h₁,h₂]

end
end ZilberPink.Transport.Replica
