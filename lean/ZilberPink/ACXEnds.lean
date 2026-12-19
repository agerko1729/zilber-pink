import ZilberPink.ACXLogFrame

/-!
# A logarithmic frame at every end of the punctured sphere

The frame at infinity uses the reciprocal coordinate. The
frames at different ends need not agree or extend globally.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {P : Finset ℂ} {A B F : ℂ → Mat r}

noncomputable def atInfinity (A : ℂ → Mat r) (z : ℂ) : Mat r := -(z^2)⁻¹ • A z⁻¹

structure LogarithmicEnds (P : Finset ℂ) (A : ℂ → Mat r) : Prop where
  finite : ∀ p ∈ P, LogFrameAt A p
  infinite : LogFrameAt (atInfinity A) 0

private theorem eventually_large_inv (R : ℝ) : ∀ᶠ z : ℂ in 𝓝[≠] 0, R ≤ ‖z⁻¹‖ :=
  (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually (eventually_ge_atTop R)

theorem LogCoefficients.logarithmicEnds (h : LogCoefficients P A) : LogarithmicEnds P A := by
  constructor
  · intro p hp
    obtain ⟨K,hK⟩ := h.finite p hp
    exact logFrameAt_of_bound hK
  obtain ⟨K,R,hR⟩ := h.infinite
  apply logFrameAt_of_bound (K := K)
  filter_upwards [eventually_large_inv R,self_mem_nhdsWithin] with z hz hn
  have he : ‖z‖ * (‖z‖^2)⁻¹ = ‖z‖⁻¹ := by
    have h₀ : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
  simpa only [atInfinity,norm_smul,norm_neg,norm_inv,norm_pow,sub_zero,← mul_assoc,he] using hR z⁻¹ hz

theorem powerBoundInfinity_of_inv {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (h : PowerBoundAt (fun z => f z⁻¹) 0) : PowerBoundInfinity f := by
  obtain ⟨N,C,hC⟩ := h
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC)
  refine ⟨N,|C|,δ⁻¹+1,abs_nonneg _,fun z hz => ?_⟩
  have hv : δ⁻¹ < ‖z‖ := (lt_add_one _).trans_le hz
  have hp : 0 < ‖z‖ := (inv_pos.mpr hδ).trans hv
  have hb : z⁻¹ ∈ Metric.ball 0 δ := by
    rw [mem_ball_zero_iff,norm_inv]
    exact (inv_lt_comm₀ hp hδ).mpr hv
  have he := (h hb (inv_ne_zero (norm_pos_iff.mp hp))).trans (le_abs_self C)
  simpa only [inv_inv,sub_zero,norm_inv,inv_pow,inv_mul_eq_div,div_le_iff₀ (pow_pos hp N)] using he

theorem Horizontal.regular_of_logarithmicEnds (h : Horizontal P A B F)
    (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) : Regular P F := by
  apply regular_of_power_bounds h.analytic
  · intro p hp
    apply powerBoundAt_of_logFrames (ha.finite p hp) (hb.finite p hp)
    exact (eventually_off P p).mono (fun z hz => h z hz)
  apply powerBoundInfinity_of_inv
  apply powerBoundAt_of_logFrames ha.infinite hb.infinite
  obtain ⟨R,hR⟩ := off_large P
  filter_upwards [eventually_large_inv R,self_mem_nhdsWithin] with z hz hn
  have hh := (h _ (hR _ hz)).scomp z (hasDerivAt_inv hn)
  simpa only [Function.comp_def,atInfinity,smul_sub,smul_mul_assoc,mul_smul_comm] using hh

end ZilberPink.Fuchsian
