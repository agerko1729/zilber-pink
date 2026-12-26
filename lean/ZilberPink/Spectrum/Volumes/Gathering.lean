import ZilberPink.ThermalReaders
import ZilberPink.Spectrum.Volumes.Mean
import ZilberPink.ThermalGathering

/-!
# Dilation of thermal tests on a fixed probability space

At replica number n the local evaluations are sampled at a single
temperature. We dilate all placements, including the hub and bridge
displacement, by the square root of n. Dividing prices by this factor
then changes only the effective temperature.
-/

namespace ZilberPink.Thermal

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b : ℝ}

def Spectrum.dilate (F : Spectrum I) (hb : 0 < b) : Spectrum I where
  gamma h i := F.gamma (b*h) i / b
  hub ha hab i := div_le_div_of_nonneg_right
    (F.hub (mul_pos hb ha) (mul_le_mul_of_nonneg_left hab hb.le) i) hb.le
  upper a ha := by
    refine ⟨F.height (b*a)/b, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact div_le_div_of_nonneg_right (F.le_height (mul_pos hb ha) i) hb.le
  floor := F.floor/b
  lower a ha ε he := by
    obtain ⟨i,hi⟩ := F.lower _ (mul_pos hb ha) _ (mul_pos he hb)
    refine ⟨i,?_⟩
    rw [lt_div_iff₀ hb, sub_mul, div_mul_cancel₀ _ hb.ne']
    exact hi

theorem Spectrum.dilate_height (F : Spectrum I) (hb : 0 < b) {h : ℝ} (hh : 0 < h) :
    (F.dilate hb).height h = F.height (b*h) / b := by
  refine le_antisymm ((F.dilate hb).height_le hh fun i =>
    div_le_div_of_nonneg_right (F.le_height (mul_pos hb hh) i) hb.le) ?_
  rw [div_le_iff₀ hb]
  exact F.height_le (mul_pos hb hh) fun i =>
    (div_le_iff₀ hb).mp ((F.dilate hb).le_height hh i)

theorem Spectrum.dilate_center (F : Spectrum I) (hb : 0 < b) :
    (F.dilate hb).center = F.center / b := by
  apply tendsto_nhds_unique (F.dilate hb).tendsto_center
  refine ((F.tendsto_center.comp (tendsto_id.const_mul_atTop hb)).div_const b).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  exact (F.dilate_height hb hh).symm

namespace Sectors
variable (S : Sectors μ I) (hb : 0 < b)

def dilate : Sectors μ I where
  logD := S.logD
  logQ := S.logQ
  flags := S.flags
  tau := S.tau/b
  logD_pos := S.logD_pos
  logQ_pos := S.logQ_pos
  flags_pos := S.flags_pos
  tau_pos := div_pos S.tau_pos hb
  spectrum := S.spectrum.dilate hb
  score i := S.score i/b
  arch h i x := S.arch (b*h) i x / b
  finitePrice h i := S.finitePrice (b*h) i / b
  displaced h g i := S.displaced (b*h) (b*g) i / b
  logF := S.logF
  b := S.b
  finBudget := S.finBudget
  b_pos := S.b_pos
  fin_pos := S.fin_pos
  scored h x := S.scored (b*h) x / b
  int_b := S.int_b
  int_arch h hh i := (S.int_arch _ (mul_pos hb hh) i).div_const b
  int_scored h hh := (S.int_scored _ (mul_pos hb hh)).div_const b
  frobenius := S.frobenius
  norm_arch h hh i x := by
    convert div_le_div_of_nonneg_right (S.norm_arch _ (mul_pos hb hh) i x) hb.le using 1
    dsimp only [Spectrum.dilate]
    field_simp
  norm_finite h hh i := by
    convert div_le_div_of_nonneg_right (S.norm_finite _ (mul_pos hb hh) i) hb.le using 1
    dsimp only [Spectrum.dilate]
    field_simp
  project h hh i x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (S.project _ (mul_pos hb hh) i x) hb.le
  soft h hh x := by
    obtain ⟨c,hc⟩ := S.soft _ (mul_pos hb hh) x
    refine ⟨c/b,fun p hp => ?_⟩
    obtain ⟨i,hi⟩ := hc p hp
    refine ⟨i,?_⟩
    convert div_le_div_of_nonneg_right hi hb.le using 1
    ring
  translate h hh g hg i := by
    have he := S.translate _ (mul_pos hb hh) _ (mul_pos hb hg) i
    rw [show b*h+2*(b*g) = b*(h+2*g) by ring] at he
    dsimp only [Spectrum.dilate]
    convert div_le_div_of_nonneg_right he hb.le using 1 <;> field_simp

theorem dilate_normalized (h : ℝ) (x : Ω) :
    (S.dilate hb).normalized h x = S.normalized (b*h) x / b := by
  dsimp only [normalized,dilate]
  field_simp

theorem dilate_limit {V : Ω → ℝ}
    (hv : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (V x))) (x : Ω) :
    Tendsto (fun h => (S.dilate hb).normalized h x) atTop (𝓝 (V x / b)) := by
  simp only [dilate_normalized]
  exact ((hv x).comp (tendsto_id.const_mul_atTop hb)).div_const b

theorem dilate_bridge (H : S.Bridge) : (S.dilate hb).Bridge := by
  intro h hh g hg i
  have he := H _ (mul_pos hb hh) _ (mul_pos hb hg) i
  dsimp only [margin,geometric,dilate,Spectrum.dilate] at he ⊢
  rw [integral_div]
  convert div_le_div_of_nonneg_right he hb.le using 1 <;> field_simp

end Sectors
end
end ZilberPink.Thermal

/-!
## Gathering the column indices away from the hub

Moving all indices to the same point gives geometric price zero.
Move the row index back to its hub and each column index
back to its height on the vertical axis. Subtracting the
horizontal growth leaves a quadratic charge only for
ordinary indices at nonzero height.

See Appendix A.2 of the manuscript and §H9b of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Placement
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
  {q d l : ℕ} (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
  {T : Matrix (Index q d) (Index l d) K} (σ : K →+* ℂ) (P : Pivots (T.map σ))

private theorem cloud_dist (R y : ℝ) : dist (⟨0,y⟩:ℂ) R = Real.sqrt (R^2+y^2) := by
  rw [dist_eq_norm,Complex.norm_def,Complex.normSq_apply]
  simp [pow_two]

include hw hd P in
theorem gathered_value {a R : ℝ} (ha : R ≤ a) (i : Slice (T.map σ)) :
    (plane h).value F D e T σ a i ≤ (a-R)*(Real.log d + Real.log q) +
      ∑ j, Real.sqrt (R^2+(h j)^2)*(Real.log l + Real.log (Fintype.card (D j))) := by
  have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (P.label ⟨0,P.row⟩).isLt
  have hp := F.transport hw (Raw.cloud D e T i.x) ((plane h).site a) (fun _ => (R:ℂ))
  rw [F.coincident hd, sub_zero] at hp
  simp only [hd, Fintype.sum_option, site] at hp
  apply (div_le_iff₀ i.real_pos).mpr
  rw [add_mul, Finset.sum_mul]
  refine (le_of_abs_le hp).trans_eq (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_))
  · change dist (a:ℂ) R * Real.log (Fintype.card (Fin i.p → Index q d)) = _
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr P.row.ne')
        (Nat.cast_ne_zero.mpr P.dim.ne')]
    ring
  change dist (⟨0,h j⟩:ℂ) R * Real.log (Fintype.card (Word i.p l × (Fin i.p → D j))) = _
  simp only [cloud_dist, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity : (l:ℝ)^i.p ≠ 0)
    (by positivity : (Fintype.card (D j):ℝ)^i.p ≠ 0), Real.log_pow, Real.log_pow]
  ring

omit [DecidableEq κ] [Nonempty κ] in
/-- With bounded heights the flag cost grows at most linearly
in the gathering distance. -/
theorem gathered_flags (q l : ℕ) {R Y : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ Y) (hy : ∀ j, |h j| ≤ Y) :
    (∑ j, Real.sqrt (R^2+(h j)^2) * Real.log l) ≤ (R+Y)*flagCost κ q l := by
  have hj (j : κ) : Real.sqrt (R^2+(h j)^2) ≤ R+Y := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨add_nonneg hR hY,?_⟩
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
    rw [sq_abs] at hb
    nlinarith only [hb,mul_nonneg hR hY]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_right (hj j) (Real.log_natCast_nonneg l)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  unfold flagCost
  linarith only [he,mul_nonneg (add_nonneg hR hY) (Real.log_natCast_nonneg q)]

end
end ZilberPink.Spectrum.Placement

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices MeasureTheory
open private Placement.mean_le from ZilberPink.Spectrum.GeometricBounds
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {q d l : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)
    (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

local notation "J" => matrixLaw ht hw hd h D e σ P s B μ

private theorem score_floor {M : ℝ} (hs : ∀ j, |s j| ≤ M) : -M ≤ (J).spectrum.floor := by
  change -M ≤ sInf (Set.range (s ∘ P.label))
  refine le_csInf ⟨_, Set.mem_range_self (⟨0,P.row⟩ : Fin q)⟩ ?_
  rintro _ ⟨i,rfl⟩
  exact (abs_le.mp (hs _)).1

private theorem gathered_score {R M : ℝ} (hR : 0 < R) (hs : ∀ j, |s j| ≤ M) (i : Slice (T.map σ)) :
    (J).H (2*R) i + i.meanScore s ≤ R * (Real.log d + Real.log q) +
      (∑ j, Real.sqrt (R^2+(h j)^2) * Real.log (Fintype.card (D j))) +
      (M + ∑ j, Real.sqrt (R^2+(h j)^2) * Real.log l) := by
  have hg := Placement.gathered_value F hw hd h D e σ P (show R ≤ 2*R by linarith) i
  have hm := Placement.mean_le i s M (fun j => le_of_abs_le (hs j))
  simp only [mul_add,Finset.sum_add_distrib] at hg
  change (Placement.plane h).value F D e T σ (2*R) i + i.meanScore s ≤ _
  linarith only [hg,hm]

/-- A bound for the common target of the mean error estimate.
Only ordinary dimensions at nonzero height contribute to the quadratic term. -/
theorem matrix_center {R M : ℝ} (hR : 0 < R) (hs : ∀ j, |s j| ≤ M) :
    -M ≤ (J).spectrum.center ∧
    (J).spectrum.center ≤ M + (∑ j, Real.sqrt (R^2+(h j)^2) * Real.log l) +
      (∑ j, (h j)^2 * Real.log (Fintype.card (D j))) / (2*R) - R * Real.log q := by
  refine ⟨(score_floor ht hw hd h D e σ P s B μ hs).trans (J).spectrum.floor_le,?_⟩
  have hh : 0 < 2*R := by positivity
  have hj (j : κ) : Real.sqrt (R^2+(h j)^2) * Real.log (Fintype.card (D j)) ≤
      R * Real.log (Fintype.card (D j)) + (h j)^2 * Real.log (Fintype.card (D j)) / (2*R) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hh]
    have he := mul_le_mul_of_nonneg_right (extra_distance hR (h j))
      (Real.log_natCast_nonneg (Fintype.card (D j)))
    linarith only [he]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hj j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,cloud_log_dim D e,← Finset.sum_div] at he
  refine ((J).spectrum.center_le hh).trans ((J).spectrum.height_le hh fun i => ?_)
  have hg := gathered_score ht hw hd h D e σ P s B μ hR hs i
  change (J).H (2*R) i + i.meanScore s - 2*R*(Real.log d + Real.log q) ≤ _
  linarith only [hg,he]

/-- The scale budget excludes ordinary factors at height zero.
The flag and score budget is independent of the ordinary dimensions. -/
theorem matrix_center_bound (t : Thermal.Scale) {C M A : ℝ} (hC : 0 ≤ C)
    (hy : ∀ j, |h j| ≤ C*τ*t.k)
    (hwgt : τ^2 * ∑ j ∈ Finset.univ.filter (fun j => h j ≠ 0), Real.log (Fintype.card (D j)) ≤ C*t.r)
    (hs : ∀ j, |s j| ≤ M)
    (hFlag : M + (∑ j, Real.sqrt (t.signal^2+(h j)^2) * Real.log l) ≤ A*t.signal) :
    |(J).spectrum.center| ≤ (A+C^3/2)*t.signal := by
  refine (J).sectors.center_bound t hC (fun j => Real.log_natCast_nonneg (Fintype.card (D j)))
    (cloud_log_dim D e) hy hwgt ?_ ?_
  · have hu := score_floor ht hw hd h D e σ P s B μ hs
    have hf : 0 ≤ ∑ j, Real.sqrt (t.signal^2+(h j)^2) * Real.log l :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg l)
    change -A*t.signal ≤ (J).spectrum.floor
    linarith only [hu,hf,hFlag]
  intro i
  rw [(J).geometric_eq]
  exact (gathered_score ht hw hd h D e σ P s B μ t.signal_pos hs i).trans (add_le_add le_rfl hFlag)

end
end ZilberPink.Spectrum.Adelic

/-!
## Bounding the center after a common dilation

Gather the undivided cloud at horizontal distance `b * t.signal`.
The ordinary dimension budget at effective temperature `τ / b`
is needed only at nonzero heights.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices MeasureTheory
noncomputable section

private theorem scaled_quadratic {κ : Type} [Fintype κ] (t : Thermal.Scale)
    {b C u : ℝ} {h d : κ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hy : ∀ j, |h j| ≤ C*u*t.k)
    (hw : u^2 * ∑ j ∈ Finset.univ.filter (fun j => h j ≠ 0), d j ≤ C*t.r) :
    (∑ j, (b*h j)^2 * d j) ≤ C^3 * (b*t.signal)^2 := by
  have hj (j : κ) : (b*h j)^2 * d j ≤ (b*C*u*t.k)^2 * (if h j ≠ 0 then d j else 0) := by
    by_cases hz : h j = 0
    · simp [hz]
    rw [if_pos hz]
    have he := pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
    rw [sq_abs] at he
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg b) (hd j))]
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
  rw [← Finset.mul_sum, ← Finset.sum_filter] at he
  rw [Scale.signal, mul_pow, mul_pow, Real.sq_sqrt t.r_pos.le]
  linarith only [he, mul_le_mul_of_nonneg_left hw (sq_nonneg (b*C*t.k))]

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {q d l : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)
    (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

/-- The target bound in the original placement and score units. -/
theorem matrix_center_dilate (t : Thermal.Scale) {b C : ℝ}
    (hb : 0 < b) (hτ : τ/b ≤ 1) (hC : 1 ≤ C)
    (hy : ∀ j, |h j| ≤ C*(τ/b)*t.k) (hs : ∀ j, |s j| ≤ C*t.signal)
    (hf : Placement.flagCost κ q l ≤ C)
    (hwgt : (τ/b)^2 * ∑ j ∈ Finset.univ.filter (fun j => h j ≠ 0),
      Real.log (Fintype.card (D j)) ≤ C*t.r) :
    let J := matrixLaw ht hw hd (fun j => b*h j) D e σ P (fun j => b*s j) B μ
    |(J.sectors.dilate hb).spectrum.center| ≤ (C+(1+C)*C+C^3/2)*t.signal := by
  let R := b*t.signal
  have hR : 0 < R := mul_pos hb t.signal_pos
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hk : t.k ≤ t.signal := by
    have hr : 1 ≤ Real.sqrt t.r := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt t.r_one
    exact le_mul_of_one_le_right t.k_pos.le hr
  have hY : C*(τ/b)*t.k ≤ C*t.signal :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc hτ) t.k_pos.le).trans
      (mul_le_mul_of_nonneg_left hk hc)
  have scaled {y : ℝ} (h₁ : |y| ≤ C*t.signal) : |b*y| ≤ C*R := by
    rw [abs_mul, abs_of_pos hb, show C*R = b*(C*t.signal) by unfold R; ring]
    exact mul_le_mul_of_nonneg_left h₁ hb.le
  have hflag := (Placement.gathered_flags (fun j => b*h j) q l hR.le (mul_nonneg hc hR.le)
    (fun j => scaled ((hy j).trans hY))).trans
      (mul_le_mul_of_nonneg_left hf (add_nonneg hR.le (mul_nonneg hc hR.le)))
  have hquad : (∑ j, (b*h j)^2 * Real.log (Fintype.card (D j))) / (2*R) ≤ C^3/2*R := by
    rw [div_le_iff₀ (by positivity : 0 < 2*R)]
    refine (scaled_quadratic (b := b) t (fun j => Real.log_natCast_nonneg (Fintype.card (D j)))
      hy hwgt).trans_eq ?_
    unfold R
    ring
  let J := matrixLaw ht hw hd (fun j => b*h j) D e σ P (fun j => b*s j) B μ
  obtain ⟨hl, hu⟩ := matrix_center ht hw hd (fun j => b*h j) D e σ P (fun j => b*s j) B μ hR
    (fun j => scaled (hs j))
  change |(J.spectrum.dilate hb).center| ≤ _
  rw [Thermal.Spectrum.dilate_center, abs_div, abs_of_pos hb, div_le_iff₀ hb, mul_assoc,
    mul_comm t.signal b]
  change |J.spectrum.center| ≤ (C+(1+C)*C+C^3/2)*R
  dsimp only [J]
  rw [abs_le]
  constructor
  · linarith only [hl, show 0 ≤ ((1+C)*C+C^3/2)*R by positivity]
  linarith only [hu, hflag, hquad, mul_nonneg hR.le (Real.log_natCast_nonneg q)]

end
end ZilberPink.Spectrum.Adelic
