import ZilberPink.InertiaPlace
import ZilberPink.ZEEnds
import ZilberPink.RiemannArithmeticLoops

/-!
# Positive meridians in the affine coordinate, including infinity
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover Energy.Hermitian

variable {P : Finset ℂ} {z : punctured P} {a : Loops z}

def Meridian (b : Place) (a : Loops z) : Prop :=
  match b with
  | none => ∃ R r, 0 < R ∧ R < r ∧ infinityEnd R ⊆ punctured P ∧
      PeripheralLoop (puncturedCover P z) 0 r a
  | some p => ∃ R r, 0 < r ∧ r < R ∧ finiteEnd p R ⊆ punctured P ∧
      PeripheralLoop (puncturedCover P z) p r a

variable {b : Place}

theorem Meridian.exists_end (h : Meridian b a) :
    ∃ (p : ℂ) (U : Set ℂ) (D : EndSheets (puncturedCover P z) p U),
      D.a = a ∧ (∀ᶠ t in 𝓝[≠] (0:ℂ), b.input t ∈ U) ∧
      ∀ δ > (0:ℝ), ∃ r, PeripheralLoop (puncturedCover P z) p r a ∧
        ∀ t : ℝ, ‖b.output (around p r t)‖ ∈ Ioo 0 δ := by
  cases b with
  | some p =>
    obtain ⟨R,r,hr,hr',hU,ha⟩ := h
    obtain ⟨D,hD,he⟩ := (EndAngle.finite_geometry p (hr.trans hr')).sheets_of_peripheral
      (punctured_rightDeck P z) hU hr (around_finite hr hr') ha
    refine ⟨p,_,D,he,?_,?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) (hr.trans hr')),
        self_mem_nhdsWithin] with t ht hn
      change 0 < ‖p+t-p‖ ∧ ‖p+t-p‖ < R
      rw [add_sub_cancel_left]
      exact ⟨norm_pos_iff.mpr hn,mem_ball_zero_iff.mp ht⟩
    intro δ hδ
    obtain ⟨u,hu,humin⟩ := exists_between (lt_min (hr.trans hr') hδ)
    refine ⟨u,he ▸ hD.peripheral hu (around_finite hu (lt_of_lt_of_le humin (min_le_left _ _))),fun t => ?_⟩
    change ‖around p u t - p‖ ∈ Ioo 0 δ
    rw [EndAngle.around_norm p hu]
    exact ⟨hu,lt_of_lt_of_le humin (min_le_right _ _)⟩
  | none =>
    obtain ⟨R,r,hR,hr,hU,ha⟩ := h
    obtain ⟨D,hD,he⟩ := (EndAngle.infinity_geometry hR).sheets_of_peripheral
      (punctured_rightDeck P z) hU (hR.trans hr) (around_infinity hR hr) ha
    refine ⟨0,_,D,he,?_,?_⟩
    · exact (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually (eventually_gt_atTop R)
    intro δ hδ
    obtain ⟨u,hmax⟩ := exists_gt (max R δ⁻¹)
    have hu := lt_of_le_of_lt (le_max_left _ _) hmax
    refine ⟨u,he ▸ hD.peripheral (hR.trans hu) (around_infinity hR hu),fun t => ?_⟩
    have hn := EndAngle.around_norm 0 (hR.trans hu) t
    rw [sub_zero] at hn
    change ‖(around 0 u t)⁻¹‖ ∈ Ioo 0 δ
    rw [norm_inv,hn]
    exact ⟨inv_pos.mpr (hR.trans hu),(inv_lt_comm₀ (hR.trans hu) hδ).mpr
      (lt_of_le_of_lt (le_max_right _ _) hmax)⟩

end
end ZilberPink.RiemannCover.Inertia
