import ZilberPink.TransvectionExamples
import ZilberPink.LegendreMoving

/-!
# A rational elliptic pencil with an attained atypical point
-/

namespace ZilberPink.Legendre.Dilation

open Set Coordinates AffineLine
noncomputable section

abbrev slopeBase (c : ℂ) : ModelObj := ⟨Space (poles c),2,model _,smooth _⟩

theorem half_algebraic : IsAlgebraic ℚ (1/2:ℂ) := by
  rw [one_div,IsAlgebraic.inv_iff,← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one

theorem center_algebraic {c : ℂ} (h : c ≠ 0) : IsAlgebraic ℚ (planePoint (center h)).val :=
  half_algebraic

/-- The moving adjoint itself has an atypical point at every domain level. -/
theorem moving_center_atypical {c : ℂ} (h : c ≠ 0) (hp : c ≠ 1) (hm : c ≠ -1)
    {z : Space (poles c)} (D : (system h).MonodromySplit (smooth _) z)
    {Γ : Subgroup (RationalChange D.s)} (hΓ : D.moving.variation.monodromyGroup z ≤ Γ)
    (hl : D.moving.variation.DomainLevel (smooth _) z Γ) :
    point (center h) ∈ D.moving.variation.atypicalByDimension hΓ := by
  let V := D.moving.variation
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl,Variation.chosenCombined,V.chosenImageNumerical_eq,
    V.imageNumerical_eq_smooth (smooth _)]
  left
  rw [V.point_numerical_iff_curve (sdim_whole _).le (analyticCover _ (whole _)),← V.domain_point,
    moving_orbits h hp hm D,(system h).domain_point,center_rank,(independent_ranks h hp hm z).2.2]
  norm_num

/-- A rational slope yields a stable curve and a moving variation satisfying
the input conditions of the immersive tests. Its atypical class is nonempty. -/
theorem rational_witness :
    ∃ (c : ℂ) (hc : IsAlgebraic ℚ c) (h : c ≠ 0), c = 1/2 ∧
      (slopeBase c).M.StableOverAlgebraics ∧ (∀ x, Nonempty (FaithfulSpread (slopeBase c) x)) ∧
      ∃ D : (system h).MonodromySplit (smooth _) (center h),
        HasAdjoint (algebraic_poles hc) (center_algebraic h) D ∧
        let W := D.moving.weighted
        W.r = 6 ∧ W.V.FullMonodromyLie (smooth _) (center h) ∧
        (∀ x, W.V.monodromyDimension x = W.r) ∧
        W.V.data.p (whole (Space (poles c))) = 1 ∧ sdim (whole (Space (poles c))) = 1 ∧
        W.V.data.a (whole (Space (poles c))) = 2 ∧
        ∃ (Γ : Subgroup (RationalChange W.r)) (hΓ : W.V.monodromyGroup (center h) ≤ Γ),
          W.V.ArithmeticLevel (smooth _) (center h) Γ ∧ point (center h) ∈ W.V.atypicalByDimension hΓ := by
  let c : ℂ := 1/2
  have hc : IsAlgebraic ℚ c := half_algebraic
  have h : c ≠ 0 := by norm_num [c]
  have hp : c ≠ 1 := by norm_num [c]
  have hm : c ≠ -1 := by norm_num [c]
  have hs : (slopeBase c).M.StableOverAlgebraics := stable_of_algebraic (algebraic_poles hc)
  have hf (x : (slopeBase c).X) : Nonempty (FaithfulSpread (slopeBase c) x) :=
    let ⟨B,_⟩ := (slopeBase c).exists_retracted_spread hs x
    ⟨B⟩
  obtain ⟨D⟩ := (system h).exists_monodromySplit_smooth (smooth _) (center h)
  obtain ⟨hr,h₁,h₂,hL⟩ := independent_moving h hp hm D
  obtain ⟨Γ,hΓ,hl⟩ := D.moving.variation.exists_arithmeticLevel (smooth _) (center h)
  exact ⟨c,hc,h,rfl,hs,hf,D,hasAdjoint h hc _ D,hr,hL,
    Variation.MonodromySplit.moving_rank_at (A := slopeBase c) D,h₁,sdim_whole _,h₂,Γ,hΓ,hl,
    moving_center_atypical h hp hm D hΓ hl.domain⟩

end
end ZilberPink.Legendre.Dilation
