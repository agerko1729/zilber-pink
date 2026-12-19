import ZilberPink.AATHeight
import ZilberPink.ZLMarked

/-!
# A scale independent of the sampled marking

Squaring the maximum of the chart cost and the intrinsic
height absorbs every fixed local comparison constant.
The two costs cannot both be subpower at this scale.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {A : Set X}

def intrinsicScale (Z : Subvariety X) : ℕ := max (M.chartCost Z) (V.intrinsicHeight Z) ^ 2

theorem chartCost_le_intrinsicScale (Z : Subvariety X) : M.chartCost Z ≤ V.intrinsicScale Z :=
  (le_max_left ..).trans (Nat.le_self_pow (by decide) _)

variable {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X}

theorem tendsto_intrinsicScale (hI : (I : Filter ℕ) ≤ atTop) (hz : ∀ i, i+2 ≤ M.chartCost (Z i)) :
    Tendsto (V.intrinsicScale ∘ Z) (I : Filter ℕ) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(eventually_ge_atTop b).filter_mono hI] with a ha
  exact ha.trans ((Nat.le_add_right a 2).trans ((hz a).trans (V.chartCost_le_intrinsicScale _)))

theorem eventually_mul_intrinsicHeight (hI : (I : Filter ℕ) ≤ atTop) (hz : ∀ i, i+2 ≤ M.chartCost (Z i))
    (C : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ V.intrinsicScale (Z a) := by
  filter_upwards [(eventually_ge_atTop C).filter_mono hI] with a ha
  rw [intrinsicScale,pow_two]
  exact Nat.mul_le_mul ((ha.trans ((Nat.le_add_right a 2).trans (hz a))).trans (le_max_left _ _)) (le_max_right _ _)

theorem not_subpower_intrinsicHeight (hc : Subpower I (M.chartCost ∘ Z) (V.intrinsicScale ∘ Z)) :
    ¬ Subpower I (V.intrinsicHeight ∘ Z) (V.intrinsicScale ∘ Z) := by
  intro h
  obtain ⟨a,ha⟩ := ((hc.max h) 3).exists
  let b := max (M.chartCost (Z a)) (V.intrinsicHeight (Z a))
  have hb : 1 < b := (V.two_le_intrinsicHeight (Z a)).trans (le_max_right _ _)
  change b^3 ≤ b^2 at ha
  exact ha.not_gt (pow_lt_pow_right₀ hb (by decide))

theorem finite_of_intrinsic_affine (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hd : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (hp : ∀ Z : ℕ → Subvariety X, (∀ i, Z i ∈ optima V.data.e (inside A)) →
      (∀ i, i+2 ≤ M.chartCost (Z i)) →
      let u := V.intrinsicScale ∘ Z
      ∃ (I : Ultrafilter ℕ) (g : ℝ), (I : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧ Nonempty (V.AffineInput I u g Z) ∧
        (M.HasLowCuts I u Z → Subpower I (M.chartCost ∘ Z) u → Subpower I (V.intrinsicHeight ∘ Z) u)) :
    (optima V.data.e (inside A)).Finite := by
  classical
  by_contra hn
  have h (i : ℕ) : ∃ Z ∈ optima V.data.e (inside A), i+2 ≤ M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (M.chartBounded_finite (i+2)).subset
      (fun Z hZ => (M.chartCost_le_iff (hd Z hZ) _).mp (ht Z hZ).le)
  choose Z hz hc using h
  obtain ⟨I,g,hI,hg,⟨e⟩,he⟩ := hp Z hz hc
  obtain ⟨ht,hl⟩ := e.optimal_lowCuts ⟨hg,V.tendsto_intrinsicScale hI hc⟩ hM hA (.of_forall hz)
  exact V.not_subpower_intrinsicHeight hl (he ht hl)

end
end ZilberPink.Coordinates.Variation
