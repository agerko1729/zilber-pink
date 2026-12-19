import ZilberPink.KummerReturns
import ZilberPink.KummerAbove
import ZilberPink.LineApproxLift

/-!
# Simultaneous packets above a one-dimensional inverse sheet

Subpower factors are absorbed by decreasing the
saving exponent. The degree in the packet bound
is the total degree over the projected coordinate.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Coordinates Filter Metric
open scoped Topology

variable {m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec m}

theorem simultaneous_projection (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hd : m = 1) (i : Fin m) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a i‖ ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (t : Vec m) (d h : ℕ),
      t ∈ ball (x a) (fineRadius u κ a) ∧ Locus.ArithmeticCost t d h ∧
        (d:ℝ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        Simultaneous (t i) (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  subst m
  rw [Subsingleton.elim i 0] at hx
  obtain ⟨ε,he,h⟩ := exists_simultaneous_returns hu hm hi hk hx
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨z,d,b,ht,hc,h,hs⟩ := ha
  refine ⟨fun _ => z,d,b,?_,hc,h,hs⟩
  rw [mem_ball,dist_comm,dist_eq_norm]
  apply (pi_norm_lt_iff (Real.exp_pos _)).mpr
  intro j
  rw [Subsingleton.elim j 0]
  exact ht

theorem lift_budget {k u δ : ℝ} {c d b : ℕ} {z : ℂ} (hk : 0 < k) (hu : 1 ≤ u) (he : 0 < δ)
    (hc : (1+(c:ℝ))^2 ≤ k^(δ/2)) (hb : (d:ℝ)*(b+u^δ) ≤ k^(1-δ))
    (hs : Simultaneous z (b+u^δ) (k^(1-δ))) :
    ((d*c:ℕ):ℝ)*((c*(1+b):ℕ)+u^(δ/2)) ≤ k^(1-δ/2) ∧
      Simultaneous z ((c*(1+b):ℕ)+u^(δ/2)) (k^(1-δ/2)) := by
  have hB : (c*(1+b):ℕ)+u^(δ/2) ≤ (1+(c:ℝ))*((b:ℝ)+u^δ) := by
    push_cast
    linarith [Real.rpow_le_rpow_of_exponent_le hu (show δ/2 ≤ δ by linarith),
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hu he.le) (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) b]
  have hK : (1+(c:ℝ))^2 * k^(1-δ) ≤ k^(1-δ/2) := calc
    _ ≤ k^(δ/2)*k^(1-δ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hk]; congr 1; ring
  refine ⟨?_,hs.rescale (by positivity) hB ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hK)⟩
  · calc
      _ ≤ ((d:ℝ)*(1+c))*((1+(c:ℝ))*(b+u^δ)) := by
        refine mul_le_mul ?_ hB (by positivity) (by positivity)
        push_cast
        linarith
      _ = (1+(c:ℝ))^2*((d:ℝ)*(b+u^δ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans hK
  · nlinarith only [Nat.cast_nonneg (α:=ℝ) c,sq_nonneg (c:ℝ)]

end
end ZilberPink.Precision.LineApprox
