import ZilberPink.YXStrip
import ZilberPink.YXGroup
import Mathlib.Analysis.Convex.Segment

/-!
# A transition is constant inside an overlap strip
-/

namespace ZilberPink.Energy.Cut.Axis

open Set Hermitian

variable (A : Axis) {P : Finset ℂ} {u v : ℂ}

theorem strip_segment (hs : A.SameStrip P (A.x u) (A.x v)) :
    segment ℝ u v ⊆ A.safe P 1 ∩ A.safe P (-1) := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  apply (A.regular_iff P _).mpr
  intro p hp
  have he : A.x (a • u + b • v) = a * A.x u + b * A.x v := by
    simp only [x, mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul]
  rw [he]
  have hh : a * A.x u + b * A.x v ∈ segment ℝ (A.x u) (A.x v) := ⟨a, b, ha, hb, hab, rfl⟩
  rcases hs p hp with h | h
  · exact ne_of_lt ((convex_Iio _).segment_subset h.1 h.2 hh)
  exact ne_of_gt ((convex_Ioi _).segment_subset h.1 h.2 hh)

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω} {S T : Sheet X}

theorem shift_eq_on_strip (hs : S.region = A.safe P 1) (ht : T.region = A.safe P (-1))
    (hv : A.SameStrip P (A.x u) (A.x v)) {a : F} (he : X.deck a (S.lift u) = T.lift u) :
    X.deck a (S.lift v) = T.lift v := by
  have h := A.strip_segment hv
  rw [← hs, ← ht] at h
  exact (S.shift a).agree T (convex_segment _ _).isPreconnected
    (h.trans inter_subset_left) (h.trans inter_subset_right)
    (left_mem_segment ℝ _ _) he (right_mem_segment ℝ _ _)

theorem transition_sample {ε : ℝ} (hn : P.Nonempty) (hε : 0 < ε)
    (hg : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε ≤ |A.x p - A.x q|)
    (hs : S.region = A.safe P 1) (ht : T.region = A.safe P (-1))
    {a : F} (ha : a ∈ S.transitions T) :
    ∃ b ∈ A.samples P ε, (∀ p ∈ P, ε ≤ |b - A.x p|) ∧
      X.deck a (S.lift (A.point b 0)) = T.lift (A.point b 0) := by
  obtain ⟨z, hz, he⟩ := ha
  rw [hs, ht, A.regular_iff] at hz
  obtain ⟨b, hb, hk, hl⟩ := A.exists_sample hn hε hg hz
  exact ⟨b, hb, hl, A.shift_eq_on_strip hs ht (by rwa [x_point]) he⟩

end ZilberPink.Energy.Cut.Axis
