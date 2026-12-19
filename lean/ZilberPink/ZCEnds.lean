import ZilberPink.ZEData
import ZilberPink.YXConclusion

/-!
# Disjoint neighborhoods at the finite and infinite punctures
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {P : Finset ℂ} {p : Ω} {t : ℝ}

noncomputable def outer (P : Finset ℂ) (t : ℝ) : Option ↥P → Set ℂ
  | none => infinityEnd (2 * sizeScale P.card t)
  | some a => finiteEnd a (gapScale P.card t)

noncomputable def outside (P : Finset ℂ) (t : ℝ) : Option ↥P → Set ℂ
  | none => {z | ‖z‖ < 4 * sizeScale P.card t}
  | some a => {z | gapScale P.card t / 2 < ‖z - a‖}

theorem open_outside (i : Option ↥P) : IsOpen (outside P t i) := by
  cases i
  · exact isOpen_lt continuous_norm continuous_const
  exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm

theorem twice_gap (q : ℕ) (t : ℝ) : 2 * gapScale q t ≤ Real.exp (-t) := by
  unfold gapScale margin
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm 2]
  have hh : 2 ≤ 32 * ((q : ℝ) + 2) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) q]
  exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

theorem compact_of_outside {z : ℂ} (h : ∀ i, z ∈ outside P t i) :
    z ∈ core P (sizeScale P.card t) (gapScale P.card t) := by
  refine ⟨le_of_lt (h none), fun a ha => ?_⟩
  rw [dist_eq_norm]
  exact le_of_lt (h (some ⟨a, ha⟩))

namespace PuncturedLine

variable (H : PuncturedLine X P p t)

include H

theorem size_at (a : ↥P) : ‖(a : ℂ)‖ + gapScale P.card t ≤ sizeScale P.card t :=
  add_le_add_left (H.size _ (Finset.mem_insert_of_mem a.property)) _

theorem gap_at (a b : ↥P) (h : a ≠ b) : 2 * gapScale P.card t ≤ dist a.val b.val :=
  (twice_gap P.card t).trans (H.gap _ (Finset.mem_insert_of_mem a.property) _
    (Finset.mem_insert_of_mem b.property) (fun hh => h (Subtype.ext hh)))

theorem inside_outer (i : Option ↥P) : outer P t i ⊆ X.base := by
  rw [H.base]
  intro z hz hn
  let a : ↥P := ⟨z, hn⟩
  cases i with
  | none =>
    change 2 * sizeScale P.card t < ‖z‖ at hz
    have hk : ‖z‖ + gapScale P.card t ≤ sizeScale P.card t := H.size_at a
    linarith only [hz, hk, gapScale_pos P.card t, sizeScale_pos P.card t]
  | some b =>
    have h : a ≠ b := by
      intro he
      have hh : 0 < ‖a.val - b.val‖ := hz.1
      rw [he, sub_self, norm_zero] at hh
      exact (lt_irrefl _ hh)
    have hk := H.gap_at a b h
    rw [dist_eq_norm] at hk
    exact hz.2.not_ge ((le_mul_of_one_le_left (gapScale_pos _ _).le (by norm_num)).trans hk)

theorem cover_outer (i : Option ↥P) : X.base ⊆ outer P t i ∪ outside P t i := by
  intro z hz
  by_cases hi : z ∈ outside P t i
  · exact .inr hi
  left
  cases i with
  | none =>
    change 2 * sizeScale P.card t < ‖z‖
    have h : 4 * sizeScale P.card t ≤ ‖z‖ := le_of_not_gt hi
    linarith only [h, sizeScale_pos P.card t]
  | some a =>
    have h : ‖z - a.val‖ ≤ gapScale P.card t / 2 := le_of_not_gt hi
    have he : z ≠ a.val := by
      rw [H.base] at hz
      exact fun he => hz (he.symm ▸ a.property)
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr he), by linarith only [h, gapScale_pos P.card t]⟩

theorem outer_disjoint (i j : Option ↥P) (h : i ≠ j) : Disjoint (outer P t i) (outer P t j) := by
  have hk (a : ↥P) : Disjoint (outer P t none) (outer P t (some a)) := by
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    change 2 * sizeScale P.card t < ‖z‖ at hz
    have hm := norm_sub_norm_le z a.val
    linarith only [hm, H.size_at a, hz, hw.2, sizeScale_pos P.card t]
  rcases i with _ | a <;> rcases j with _ | b
  · exact (h rfl).elim
  · exact hk _
  · exact (hk _).symm
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  have he := H.gap_at a b (fun he => h (congrArg some he))
  have ht := dist_triangle a.val z b.val
  rw [dist_comm a.val z, dist_eq_norm z a.val, dist_eq_norm z b.val] at ht
  linarith only [hz.2, hw.2, he, ht]

end PuncturedLine
end ZilberPink.Energy.Cut
