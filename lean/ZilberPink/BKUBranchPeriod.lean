import ZilberPink.SaturatedPeriod
import ZilberPink.SmoothOrbit
import ZilberPink.AffineLine
import ZilberPink.AffinePowerPeriod
import ZilberPink.PeriodOrderRepresentation
import ZilberPink.MTDirectQuotient
import ZilberPink.MTPullbackRanks
import ZilberPink.SPDimension

/-!
# Period defect and orbit dimension on dominant correspondences

A strict decrease in period defect on a smooth irreducible base forces
a loss of at least two orbit dimensions. For a curve in a product of two
punctured lines with the external sum variation, the converse holds.
At least one projection is dominant and each factor contributes at most
one period dimension.
-/

namespace ZilberPink.Coordinates.Variation

section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {Y : Subvariety X}

include hs in
theorem period_lt_of_domain_lt (h : V.data.a Y < V.data.a (whole X)) :
    V.data.p Y < V.data.p (whole X) := by
  refine lt_of_le_of_ne (V.period_mono (le_whole Y)) fun he => ?_
  exact h.ne (V.domain_eq_smooth hs (le_whole Y) (V.group_eq_of_full_period hs he))

include hs in
theorem loss_ge_two_of_image_defect_lt
    (h : V.data.a Y - V.data.p Y < V.data.a (whole X) - V.data.p (whole X)) :
    V.data.a Y + 2 ≤ V.data.a (whole X) := by
  have hl := V.period_mono (le_whole Y)
  have hp := V.period_lt_of_domain_lt hs (Y := Y) (by omega)
  omega

end

open AffineLine

variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r)
    (W : Variation (model Q) s) (hw : W.weight = V.weight)
    {Y : Subvariety ((model P).Product (model Q))}

theorem branch_loss_ge_two
    (h : (V.productSum W hw).data.a Y - (V.productSum W hw).data.p Y <
      (V.productSum W hw).data.a (whole _) - (V.productSum W hw).data.p (whole _)) :
    (V.productSum W hw).data.a Y + 2 ≤ (V.productSum W hw).data.a (whole _) :=
  (V.productSum W hw).loss_ge_two_of_image_defect_lt
    ((model P).smooth_segre (model Q) (smooth P) (smooth Q)) h

variable (h₁ : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P))
    (h₂ : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q))

include h₁ in
private theorem first_period_le : V.data.p (whole _) ≤ (V.productSum W hw).data.p Y := by
  let f := (model P).regular_fst (model Q)
  let g := (model P).regular_snd (model Q)
  have hs := (model P).smooth_segre (model Q) (smooth P) (smooth Q)
  rw [← h₁, ← V.pullback_period f (smooth P) Y]
  exact ((W.pullback g).directSum_quotient_right (V.pullback f) hw).representation.period_le hs Y

include h₂ in
private theorem second_period_le : W.data.p (whole _) ≤ (V.productSum W hw).data.p Y := by
  let f := (model P).regular_fst (model Q)
  let g := (model P).regular_snd (model Q)
  have hs := (model P).smooth_segre (model Q) (smooth P) (smooth Q)
  rw [← h₂, ← W.pullback_period g (smooth Q) Y]
  exact ((W.pullback g).directSum_quotient_left (V.pullback f) hw).representation.period_le hs Y

include h₁ h₂ in
/-- On any dominant correspondence with smaller orbit dimension, both factors
vary. The product has period dimension two and the correspondence has one. -/
theorem branch_periods
    (h : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _)) :
    V.data.p (whole _) = 1 ∧ W.data.p (whole _) = 1 ∧
      (V.productSum W hw).data.p (whole _) = 2 ∧ (V.productSum W hw).data.p Y = 1 := by
  have hs := (model P).smooth_segre (model Q) (smooth P) (smooth Q)
  have hv := first_period_le V W hw h₁
  have hh := second_period_le V W hw h₂
  have hv' := (V.period_le_sdim (whole _)).trans_eq (sdim_whole P)
  have hw' := (W.period_le_sdim (whole _)).trans_eq (sdim_whole Q)
  have he := V.productSum_period W hw
  have hp := (V.productSum W hw).period_lt_of_domain_lt hs h
  omega

include h₁ h₂ in
theorem branch_defect_iff :
    (V.productSum W hw).data.a Y - (V.productSum W hw).data.p Y <
      (V.productSum W hw).data.a (whole _) - (V.productSum W hw).data.p (whole _) ↔
    (V.productSum W hw).data.a Y + 2 ≤ (V.productSum W hw).data.a (whole _) := by
  refine ⟨V.branch_loss_ge_two W hw, fun h => ?_⟩
  obtain ⟨_, _, hX, hY⟩ := V.branch_periods W hw h₁ h₂ (by omega)
  omega

theorem branch_dominates_of_dim_pos (hd : 0 < sdim Y) :
    ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∨
    ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) := by
  by_contra! h
  let A := ((model P).regular_fst (model Q)).imageClosure Y
  let B := ((model P).regular_snd (model Q)).imageClosure Y
  have ha := sdim_strictMono (smooth P).1 (lt_of_le_of_ne (le_whole A) h.1)
  have hb := sdim_strictMono (smooth Q).1 (lt_of_le_of_ne (le_whole B) h.2)
  have hs := ((model P).smooth_segre (model Q) (smooth P) (smooth Q)).1
  have hy : Y ≤ (model P).productVariety (model Q) A B :=
    fun x hx => ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩
  have hdim := (sdim_strictMono hs).monotone hy
  rw [(model P).sdim_productVariety] at hdim
  rw [sdim_whole] at ha hb
  omega

/-- The projection onto one factor retains that factor's period dimension. -/
theorem branch_curve_period_loss (hd : 0 < sdim Y) :
    (V.productSum W hw).data.p (whole _) ≤ (V.productSum W hw).data.p Y + 1 := by
  rw [V.productSum_period W hw]
  rcases branch_dominates_of_dim_pos hd with h | h
  · exact add_le_add (first_period_le V W hw h)
      ((W.period_le_sdim (whole _)).trans_eq (sdim_whole Q))
  rw [add_comm (V.data.p (whole _))]
  exact add_le_add (second_period_le V W hw h)
    ((V.period_le_sdim (whole _)).trans_eq (sdim_whole P))

/-- This includes the horizontal and vertical fibers. -/
theorem branch_curve_defect_iff (hd : sdim Y = 1) :
    (V.productSum W hw).data.a Y - (V.productSum W hw).data.p Y <
      (V.productSum W hw).data.a (whole _) - (V.productSum W hw).data.p (whole _) ↔
    (V.productSum W hw).data.a Y + 2 ≤ (V.productSum W hw).data.a (whole _) := by
  refine ⟨V.branch_loss_ge_two W hw, fun h => ?_⟩
  have hp := V.branch_curve_period_loss W hw (Y := Y) (by omega)
  omega

end ZilberPink.Coordinates.Variation
