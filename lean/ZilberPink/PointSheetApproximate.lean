import ZilberPink.PointSheetDyadic
import ZilberPink.PointSheetComponent

/-!
# Arithmetic approximation near a separated sample

The approximating tuple satisfies every chart relation, even
if the base is only locally closed in projective space.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

def ArithmeticSheet (Y : Subvariety X) (j : Fin n) (x : X) (d : ℕ) : Prop :=
  ∀ y ∈ (Y : Set X), M.rep y j ≠ 0 → dist (M.chart j y) (M.chart j x) < Real.exp (-(d:ℝ))/2 →
    ∀ m : ℕ, 2/(2:ℝ)^m < Real.exp (-(d:ℝ))/2 → ‖M.chart j y‖+1 ≤ (2:ℝ)^m →
      ∃ w : Vec n, (∀ p ∈ M.chartIdeal j (Y : Set X), eval w p = 0) ∧
        dist w (M.chart j y) ≤ 2*n*(2/(2:ℝ)^m) ∧ Locus.ArithmeticCost w d (d*(3*m+2))

variable {M} {k : ℕ → ℕ} {x : ℕ → X} {c : ℕ}

theorem ArithmeticSheet.mono {Y : Subvariety X} {z : X} {a b : ℕ} (h : M.ArithmeticSheet Y j z a)
    (hab : a ≤ b) : M.ArithmeticSheet Y j z b := by
  intro y hy hyj hd m hm hv
  have he : Real.exp (-(b:ℝ))/2 ≤ Real.exp (-(a:ℝ))/2 := by gcongr
  obtain ⟨w,hw,hv,hc⟩ := h y hy hyj (hd.trans_le he) m (hm.trans_le he) hv
  exact ⟨w,hw,hv,hc.mono hab (Nat.mul_le_mul_right _ hab)⟩

private theorem lower_radius (a : ℕ) (ha : 0 < u a) (d : ℕ) :
    Real.exp (-((u a ^ (d*2) : ℕ):ℝ)) ≤ fineRadius u d a := by
  unfold fineRadius fineScale
  rw [Real.exp_le_exp,Real.rpow_natCast,Nat.cast_pow,pow_mul,pow_two,neg_mul,neg_le_neg_iff]
  have hp : 0 < (u a : ℝ)^d := by positivity
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) hp.le

variable [IrreducibleSpace X]

theorem BaseSamples.arithmeticSheet (h : M.BaseSamples L u c j Z x)
    (hM : M.StableOverAlgebraics) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hk : Subpower L k u) (hZ : ∀ᶠ a in (L : Filter ℕ), Z a ∈ M.chartBounded (k a))
    (hb : ∀ᶠ a in (L : Filter ℕ), ‖M.chart j (x a)‖ ≤ k a) :
    ∀ᶠ a in (L : Filter ℕ), M.ArithmeticSheet (Z a) j (x a) (u a ^ ((c+1)*2)) := by
  have ht : 0 ≤ (c:ℝ) ∧ Tendsto u (L : Filter ℕ) atTop := ⟨Nat.cast_nonneg _,hu⟩
  have hm (i) : Moderate L u c (fun a => (M.chart j ∘ x) a i) := by
    intro r hr
    filter_upwards [hb,moderate_of_subpower ht hk r hr] with a hb hr
    rw [Complex.norm_natCast] at hr
    exact (norm_le_pi_norm _ _).trans (hb.trans hr)
  obtain ⟨B⟩ := h.exists_locus hu
  let N := B.N
  have hc : (c:ℝ) < (↑(c+1) : ℝ) := by exact_mod_cast Nat.lt_succ_self c
  obtain ⟨i,hi,hF⟩ := N.independent_fine_sheets ht hm h.gap
  obtain ⟨b,hb,hb'⟩ := N.exists_relativeLift ht hm hi hc
  have hd := ((subpower_const hu (Module.finrank ℚ Gaussian.field)).mul hb) 1
  filter_upwards [B.eq_of_chartBounded h hu hk hZ,B.prime_ideal_eq_of_mem h.mem hu hM,
    h.contained N,hF _ hc,hb',hd,hb 1,hu.eventually (eventually_gt_atTop 0)]
    with a he hp hz hF hb' hd hb ha
  rw [he] at hp
  rw [pow_one] at hd hb
  obtain ⟨F⟩ := hF
  intro y hy hyj hdist m hm hv
  have hrad := div_le_div_of_nonneg_right (lower_radius a ha (c+1)) (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨w,hw,hv,hcost⟩ := F.approximate (hdist.trans_le hrad)
    ((N.equations_iff a _).mp (hz hy hyj)) (hm.trans_le hrad)
    (fun i' => (add_le_add_left (norm_le_pi_norm _ _) 1).trans hv) hb'
  have hbnd : u a ≤ u a ^ ((c+1)*2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right ha (show 1 ≤ (c+1)*2 by omega)
  exact ⟨w,fun p h => hw p (hp.symm ▸ h),hv,
    hcost.mono (hd.trans hbnd) (Nat.mul_le_mul_right _ (hb.trans hbnd))⟩

end
end ZilberPink.Coordinates.ProjectiveModel
