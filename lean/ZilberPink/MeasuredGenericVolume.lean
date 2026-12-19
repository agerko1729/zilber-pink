import ZilberPink.MeasuredGroupHeight
import ZilberPink.ACEIntrinsic

/-!
# Lower volume bounds in transported generic markings

Each subvariety may use a different generic point and
a different integral isometry into the common marking.
No norm bound on these isometries is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X}

open Jets Tensor

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X}

def HasGenericVolume (V : Variation M r) (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X) : Prop :=
  ∃ (x : X) (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ a in (I : Filter ℕ), ∃ (s : V.GenericMark x (Z a)) (k : ℝ),
    1 < k ∧ k ≤ (u a : ℝ)^c ∧ VolumeTest s.group (equationDegree V.weight V.label) k C

theorem HasGenericVolume.height (h : V.HasGenericVolume I u Z) (hs : M.Smooth) (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∃ N : ℕ, ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (Z a) ≤ (u a)^N := by
  obtain ⟨x,C,c,hC,h⟩ := h
  let l := equationDegree V.weight V.label
  let q := Fintype.card (Slot r l × Slot r l)
  obtain ⟨d,hd,hL⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q x)
  obtain ⟨B,N,hB,hD⟩ := uniform_pointHeight_of_detector V.weight V.label l q
  let A := (d:ℝ)*B
  obtain ⟨m,hm⟩ := exists_nat_ge (4*C*q)
  refine ⟨(c*m+1)*N+1,?_⟩
  have ht : Tendsto (fun a => (u a : ℝ)) (I : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu
  filter_upwards [h,ht.eventually (eventually_ge_atTop (max 2 A))] with a h ht
  obtain ⟨s,k,hk,hu,h⟩ := h
  have hd := equations_at_degree V.weight V.label _ s.polarized.basis
  obtain ⟨F,h₁,h₂,hF⟩ := h.detector s.rational hd hk hC
  have hb : k^(4*C*q) ≤ (u a : ℝ)^(c*m) := by
    refine (Real.rpow_le_rpow_of_exponent_le hk.le hm).trans ?_
    rw [Real.rpow_natCast,pow_mul]
    exact pow_le_pow_left₀ (zero_lt_one.trans hk).le hu m
  have hl := (V.intrinsicBound_transport_iff hs s.mem s.generic s.e s.integral s.isometry _).mpr (hL s.frame)
  have hi := V.intrinsicHeight_le (Z a) hl
  have hh : (V.intrinsicHeight (Z a) : ℝ) ≤ A*(1+(u a:ℝ)^(c*m))^N := by
    have h := hD _ _ s.polarized F h₁ h₂ _ (by positivity) (fun t => (hF t).trans hb)
    unfold A
    rw [mul_assoc]
    exact (Nat.cast_le.mpr hi).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have hu' : 2 ≤ (u a : ℝ) := (le_max_left _ _).trans ht
  have h₃ : 1 + (u a : ℝ)^(c*m) ≤ (u a : ℝ)^(c*m+1) := by
    rw [pow_succ]
    have hh := one_le_pow₀ (one_le_two.trans hu') (n := c*m)
    nlinarith only [hh,hu']
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,pow_succ',pow_mul]
  exact hh.trans (mul_le_mul ((le_max_right _ _).trans ht) (pow_le_pow_left₀ (by positivity) h₃ N)
    (by positivity) (Nat.cast_nonneg _))

end ZilberPink.Coordinates.Variation
