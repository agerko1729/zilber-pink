import ZilberPink.PointMotionDisplaced
import ZilberPink.CMHeightBudget

/-!
# A polynomial-cost algebraic point on every arithmetic subvariety

Displacement in a largest-coordinate chart keeps the rounded
point off the missing boundary even on a noncompact model.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem StableOverAlgebraics.exists_small_point (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ x ∈ (Z : Set X), Chow.DefinedOverAlgebraics M.chow {x} ∧
        Legendre.pointBudget M x ≤ (2 + M.chartCost Z)^N := by
  classical
  by_contra! h
  choose Z hZ hn using fun a : ℕ => h (a*a)
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let k := fun a => 2+M.chartCost (Z a)
  let u := fun a => k a ^ a
  have hk (a) : 2 ≤ k a := Nat.le_add_right ..
  have hu : Tendsto u (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hL] with a ha
    exact (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (hk a) _)
  obtain ⟨c,hc⟩ := hM.exists_separatedSheet
  have hb : ∀ᶠ a in (L : Filter ℕ), ∃ b, M.SeparatedSheet (Z a) (u a) (u a ^ c) b := by
    filter_upwards [hu.eventually hc,(eventually_ge_atTop 1).filter_mono hL] with a hc ha
    apply hc _ ((M.chartCost_le_iff (hZ a) _).mp ?_)
    have ht := Nat.pow_le_pow_right (zero_lt_two.trans_le (hk a)) ha
    rw [pow_one] at ht
    exact (Nat.le_add_left _ 2).trans ht
  let b := fun a => if h : ∃ b, M.SeparatedSheet (Z a) (u a) (u a ^ c) b then h.choose
      else Classical.arbitrary X
  have he : ∀ᶠ a in (L : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a ^ c) (b a) :=
    hb.mono fun a ha => by simpa only [b,dif_pos ha] using ha.choose_spec
  have hj : ∀ᶠ a in (L : Filter ℕ), ∃ j, M.rep (b a) j ≠ 0 ∧ ‖M.chart j (b a)‖ ≤ 1 := by
    apply Eventually.of_forall
    intro a
    have hh : ∃ i, M.rep (b a) i ≠ 0 := by
      by_contra! h'
      exact M.nonzero (b a) (funext h')
    obtain ⟨i,hi⟩ := hh
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖M.rep (b a) i‖) ⟨i,Finset.mem_univ _⟩
    have hp := (norm_pos_iff.mpr hi).trans_le (hj _ (Finset.mem_univ _))
    refine ⟨j,norm_pos_iff.mp hp,(pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun t => ?_)⟩
    rw [chart,norm_div,div_le_one hp]
    exact hj _ (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hj
  obtain ⟨_,_,w,N,_,hw⟩ := exists_arithmetic_displacement_stable (y := b) hM hu le_rfl he hj
    ((he.and hj).mono fun _ ht => ⟨ht.1.1.1,ht.2.1⟩) (fun _ => by simpa using negligible_zero L u c)
  obtain ⟨a,hw,ha⟩ := (hw.and ((eventually_ge_atTop (N+2)).filter_mono hL)).exists
  have ha' := hM.defined_of_chartBounded hw.2.2
  have hh := (M.chartCost_le_iff ha' _).mpr hw.2.2
  have h₁ : 2 ≤ u a := by
    have ht := Nat.pow_le_pow_right (zero_lt_two.trans_le (hk a)) (show 1 ≤ a by omega)
    rw [pow_one] at ht
    exact (hk a).trans ht
  apply (hn a (w a) hw.1 ha').not_ge
  change 2+M.chartCost (M.pointsOf w a) ≤ k a ^ (a*a)
  rw [pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right (zero_lt_two.trans_le h₁) ha)
  rw [pow_add]
  have hl : 1 ≤ u a ^ N := one_le_pow₀ (by omega)
  exact (show 2+M.chartCost (M.pointsOf w a) ≤ u a ^ N * 4 by omega).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))

end
end ZilberPink.Coordinates.ProjectiveModel
