import ZilberPink.LineApproxStrict
import ZilberPink.LineApproxPoint

/-!
# Strict degree-times-height savings on a projected disk

This estimate treats projections to zero or one
complex coordinate.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Metric Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {m : ℕ} {x : ℕ → Vec m}

theorem exists_strict_point (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) (hl : m ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e < κ ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (t : Vec m) (d h : ℕ), t ∈ ball (x a) (fineRadius u κ a) ∧ Locus.ArithmeticCost t d h ∧
        (d:ℝ)*(1+h) ≤ fineScale u e a := by
  let c := Module.finrank ℚ Gaussian.field
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · obtain ⟨e,he,he'⟩ := exists_between (hu.1.trans_lt hk)
    refine ⟨e,he,he',?_⟩
    filter_upwards [(tendsto_fineScale hu.2 he).eventually (eventually_ge_atTop (c:ℝ))] with a ha
    refine ⟨x a,c,0,mem_ball_self (Real.exp_pos _),?_,by simpa using ha⟩
    exact ⟨Gaussian.field,inferInstance,le_rfl,fun i => Fin.elim0 i,le_rfl,fun _ _ _ _ _ i => Fin.elim0 i⟩
  obtain ⟨e,he,he',h⟩ := exists_strict_root hu hm hi hk
  obtain ⟨b,hb,hb'⟩ := exists_between he'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  refine ⟨b,he.trans hb,hb',?_⟩
  filter_upwards [h,hv.eventually (scale_loss (2*c) hb)] with a h hc
  obtain ⟨f,z,hf,hd,hp,hz,ht⟩ := h
  obtain ⟨d,h,hc',he⟩ := arithmeticCost_root (m:=1) hf hd hz
  refine ⟨_,d,h,?_,hc',he.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hc)⟩
  rw [mem_ball,dist_comm,dist_eq_norm]
  apply (pi_norm_lt_iff (Real.exp_pos _)).mpr
  intro i
  rw [Subsingleton.elim i 0]
  exact ht

end
end ZilberPink.Precision.LineApprox
