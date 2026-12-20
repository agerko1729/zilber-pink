import ZilberPink.ACVFlag

/-! Rescaling a moving vector of bounded weight and a rapidly decaying error. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Module Filter WeightEstimate HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N) {α : Type*} {l : Filter α} {s : α → ℝ}

def Rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : Filter α) (s : α → ℝ) (v : α → E) :=
  ∀ k : ℤ, Tendsto (fun x => (s x : ℂ)^k • v x) l (𝓝 0)

theorem negative_power (hs : Tendsto s l atTop) {k : ℤ} (hk : k < 0) :
    Tendsto (fun x => (s x : ℂ)^k) l (𝓝 0) := by
  simpa only [Function.comp_def,Complex.ofReal_zpow,Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_zpow_atTop_zero hk).comp hs)

theorem leading_limit (hs : Tendsto s l atTop) {k : ℤ} {U : α → Vec r} {v : Vec r}
    (hu : Tendsto U l (𝓝 v)) (hk : ∀ᶠ x in l, D.Below k (U x)) :
    Tendsto (fun x => (s x : ℂ)^(-k) • (D.dilation (s x)).mulVec (U x)) l
      (𝓝 ((D.project k).mulVec v)) := by
  apply D.tendsto_coord
  intro i
  rw [D.project_coord]
  have hv := ((D.B.coord i).continuous_of_finiteDimensional.tendsto v).comp hu
  have hl : Tendsto (fun x => (s x:ℂ)^(D.grade i-k) * D.B.coord i (U x)) l
      (𝓝 (if D.grade i = k then D.B.coord i v else 0)) := by
    rcases lt_trichotomy (D.grade i) k with h|h|h
    · rw [if_neg h.ne]
      simpa only [zero_mul,Function.comp_def] using (negative_power hs (sub_neg.mpr h)).mul hv
    · simpa only [h,ite_true,sub_self,zpow_zero,one_mul,Function.comp_def] using hv
    rw [if_neg h.ne']
    exact tendsto_const_nhds.congr' (hk.mono fun x hx => by simp [hx i h])
  refine hl.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with x hx
  simp only [map_smul,Chains.dilation,D.graded_coord,smul_eq_mul]
  rw [sub_eq_add_neg,zpow_add₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  ring

theorem rapid_limit (hs : Tendsto s l atTop) {V : α → Vec r} (he : Rapid l s V) (k : ℤ) :
    Tendsto (fun x => (s x : ℂ)^(-k) • (D.dilation (s x)).mulVec (V x)) l (𝓝 0) := by
  apply D.tendsto_coord
  intro i
  refine (((D.B.coord i).continuous_of_finiteDimensional.tendsto 0).comp (he (D.grade i-k))).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply,map_smul,Chains.dilation,D.graded_coord,smul_eq_mul]
  rw [sub_eq_add_neg,zpow_add₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  ring

theorem weighted_limit (hs : Tendsto s l atTop) {k : ℤ} {U V : α → Vec r} {v : Vec r}
    (hu : Tendsto U l (𝓝 v)) (hk : ∀ᶠ x in l, D.Below k (U x)) (he : Rapid l s (fun x => V x-U x)) :
    Tendsto (fun x => (s x : ℂ)^(-k) • (D.dilation (s x)).mulVec (V x)) l
      (𝓝 ((D.project k).mulVec v)) := by
  have hh := (rapid_limit D hs he k).add (leading_limit D hs hu hk)
  simpa only [zero_add,←smul_add,←mulVec_add,sub_add_cancel] using hh

theorem rapid_transport {F B : α → Mat r} {L : Mat r}
    (hL : L.det ≠ 0) (hb : Tendsto B l (𝓝 L)) (he : Rapid l s (fun x => F x-B x))
    {U : α → Vec r} {v : Vec r} (hu : Tendsto U l (𝓝 v)) :
    Rapid l s (fun x => (F x*(B x)⁻¹).mulVec (U x)-U x) := by
  intro k
  have hi : ContinuousAt Inv.inv L := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hL
  have ht := tendsto_action (he k) (tendsto_action (hi.tendsto.comp hb) hu)
  rw [zero_mulVec] at ht
  refine ht.congr' ?_
  filter_upwards [hb.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hL)] with x hx
  dsimp only [Function.comp_apply]
  rw [smul_mulVec,sub_mulVec,mulVec_mulVec,mulVec_mulVec,
    (B x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hx),one_mulVec]

end
end ZilberPink.Coordinates.BoundaryPositivity
