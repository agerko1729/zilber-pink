import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ZilberPink.Spectrum.GeometricBounds
import ZilberPink.Spectrum.Volumes.Rank

/-!
# Width of a cloud viewed from a distant hub

The distance of the hub from the vertical line gives a lower
bound for the width. Transport of a shared bit makes the excess
over that distance decreasing and bounds it by the sum of the
distances of the cloud points from the origin. In §B1 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
the half-perimeter formula also identifies the limit. Here
we use only the widths of pairs and the modular family.
-/

namespace ZilberPink.Spectrum.Placement
open Filter
open scoped Topology
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]

def excess (W : Config ℂ → ℝ) (h : κ → ℝ) : ℝ :=
  limUnder atTop (fun a => W ((plane h).config a) - a)

variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) (h : κ → ℝ)
include F hw hd

theorem excess_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    W ((plane h).config b) - b ≤ W ((plane h).config a) - a := by
  have hb := (plane h).hub_move F hw hd ha hab (Raw.diagonal 2)
  simp only [SpectralFamily.prices, Tensor.diagonal, Nat.cast_ofNat, map_ofNat,
    show Fintype.card ((Raw.diagonal 2 : Raw (Option κ) K).site none) = 2 from Fintype.card_fin 2,
    ← add_mul] at hb
  linarith only [le_of_mul_le_mul_right hb (Real.log_pos (by norm_num))]

theorem excess_limit :
    Tendsto (fun a => W ((plane h).config a) - a) atTop (𝓝 (excess W h)) := by
  obtain ⟨c,hc⟩ := Thermal.exists_volume (fun a (_ : Unit) => W ((plane h).config a) - a)
    (fun ha hab _ => excess_mono F hw hd h ha hab)
    (fun _ => ⟨0, fun a ha => sub_nonneg.mpr ((plane h).width_lower F hw hd a ha)⟩)
  rw [excess, (hc ()).limUnder_eq]
  exact hc ()

theorem excess_bounds : 0 ≤ excess W h ∧ excess W h ≤ ∑ j, |h j| := by
  have hl := excess_limit F hw hd h
  refine ⟨ge_of_tendsto hl ((eventually_gt_atTop 0).mono fun a ha =>
    sub_nonneg.mpr ((plane h).width_lower F hw hd a ha)), le_of_tendsto hl ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  let D : Raw (Option κ) K := Raw.diagonal 2
  have hc (j) : Fintype.card (D.site j) = 2 := Fintype.card_fin 2
  have hb := F.transport hw D ((plane h).site a) (fun _ => 0)
  rw [F.coincident hd, sub_zero] at hb
  simp only [hc, hd, Nat.cast_ofNat, ← Finset.sum_mul, SpectralFamily.prices, D,
    Tensor.diagonal, map_ofNat] at hb
  have hu := le_of_mul_le_mul_right ((le_abs_self _).trans hb) (Real.log_pos (by norm_num))
  refine sub_le_iff_le_add'.mpr (hu.trans ?_)
  simp only [Fintype.sum_option, site, plane, dist_zero_right, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha]
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
  simpa using Complex.norm_le_abs_re_add_abs_im (⟨0, h j⟩ : ℂ)

end
end ZilberPink.Spectrum.Placement

/-!
## The entropy term in a two-block volume limit

Apply the first-order expansion to the two exponentials and then
to their sum under the logarithm. The dimension correction comes
from the difference between the soft sum and volume parameters.

See OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §B1.
-/

namespace ZilberPink.Spectrum.Adelic
open Filter Real
open scoped Topology
noncomputable section

variable {α : Type*} {l : Filter α} {w a x y : α → ℝ} {m n c X Y : ℝ}

private theorem expand_limit {u : α → ℝ} {U v d : ℝ} {f : ℝ → ℝ}
    (hw : Tendsto w l atTop) (hu : Tendsto (fun i => w i*(u i-U)) l (𝓝 v))
    (hf : HasDerivAt f d U) :
    Tendsto (fun i => w i*(f (u i)-f U)) l (𝓝 (v*d)) := by
  have ht : Tendsto u l (𝓝 U) := by
    rw [← zero_add U]
    refine ((hu.div_atTop hw).add_const U).congr' ?_
    filter_upwards [hw.eventually_gt_atTop 0] with i hi
    rw [mul_div_cancel_left₀ _ hi.ne', sub_add_cancel]
  have hd := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp ht
  rw [dslope_same, hf.deriv] at hd
  refine (hu.mul hd).congr' (Eventually.of_forall fun i => ?_)
  rw [Function.comp_apply, mul_assoc, ← smul_eq_mul (u i-U), sub_smul_dslope]

private theorem block_limit (hm : 0 < m) (hw : Tendsto w l atTop)
    (hc : Tendsto (fun i => w i - a i) l (𝓝 c))
    (hx : Tendsto (fun i => x i - a i*log m) l (𝓝 X)) :
    Tendsto (fun i => w i*(exp (x i/w i)-m)) l (𝓝 ((X-c*log m)*m)) := by
  have ht : Tendsto (fun i => w i*(x i/w i-log m)) l (𝓝 (X-c*log m)) := by
    refine (hx.sub (hc.mul_const (log m))).congr' ?_
    filter_upwards [hw.eventually_gt_atTop 0] with i hi
    rw [mul_sub, mul_div_cancel₀ _ hi.ne']
    ring
  simpa only [exp_log hm] using expand_limit hw ht (hasDerivAt_exp (log m))

/-- The limit is the dimension-weighted average plus the entropy correction. -/
theorem soft_limit (hm : 0 < m) (hn : 0 < n) (hw : Tendsto w l atTop)
    (hc : Tendsto (fun i => w i - a i) l (𝓝 c))
    (hx : Tendsto (fun i => x i - a i*log m) l (𝓝 X))
    (hy : Tendsto (fun i => y i - a i*log n) l (𝓝 Y)) :
    Tendsto (fun i => w i*log (exp (x i/w i)+exp (y i/w i)) - a i*log (m+n)) l
      (𝓝 ((m*X+n*Y+c*((m+n)*log (m+n)-m*log m-n*log n))/(m+n))) := by
  have hs : Tendsto (fun i => w i*(exp (x i/w i)+exp (y i/w i)-(m+n))) l
      (𝓝 ((X-c*log m)*m+(Y-c*log n)*n)) := by
    refine ((block_limit hm hw hc hx).add (block_limit hn hw hc hy)).congr'
      (Eventually.of_forall fun i => ?_)
    ring
  have hl := expand_limit hw hs (hasDerivAt_log (add_pos hm hn).ne')
  have he : ((X-c*log m)*m+(Y-c*log n)*n)*(m+n)⁻¹+c*log (m+n) =
      (m*X+n*Y+c*((m+n)*log (m+n)-m*log m-n*log n))/(m+n) := by
    field_simp
    ring
  rw [← he]
  refine (hl.add (hc.mul_const (log (m+n)))).congr' (Eventually.of_forall fun i => ?_)
  ring

end
end ZilberPink.Spectrum.Adelic

/-!
## Direct sums tagged at every leg

At fixed hub position the log price is the soft sum at width
equal to the spectral width plus half the temperature. Subtracting
the entropy term from the total volume makes it additive, also
when a row block is empty.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)

theorem logPrice_plus (C : Config ℂ) (v : InfinitePlace K)
    (X Y : Raw C.leg ℂ) (hx : X.val ≠ 0) (hy : Y.val ≠ 0) :
    let w := W C + τ/2
    let p := fun A => Real.log (U.complexPrice ht hw C v A)
    p (X.plus Y) = w * Real.log (Real.exp (p X / w) + Real.exp (p Y / w)) := by
  let w := W C + τ/2
  let p := U.complexPrice ht hw C v
  have hp : 0 < w := add_pos_of_nonneg_of_pos (hw C) (half_pos ht)
  have hX : 0 < p X := U.complex_pos ht hw C v hx
  have hY : 0 < p Y := U.complex_pos ht hw C v hy
  have he : p (X.plus Y) ^ w⁻¹ = p X ^ w⁻¹ + p Y ^ w⁻¹ :=
    U.complex_direct_full ht hw C v X Y
  have hP : 0 < p (X.plus Y) := by
    refine lt_of_le_of_ne (U.complex_nonneg ht hw C v _) fun h => ?_
    change 0 = p (X.plus Y) at h
    rw [← h,Real.zero_rpow (inv_ne_zero hp.ne')] at he
    have : 0 < p X ^ w⁻¹ + p Y ^ w⁻¹ := by positivity
    exact this.ne he
  have hl := congrArg Real.log he
  rw [Real.log_rpow hP,Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY] at hl
  change Real.log (p (X.plus Y)) = w * Real.log (Real.exp (Real.log (p X)/w) + Real.exp (Real.log (p Y)/w))
  rw [div_eq_mul_inv,div_eq_mul_inv,← hl,mul_inv_cancel_left₀ hp.ne']

def rowSize {κ : Type} (X : Raw (Option κ) ℂ) : ℝ := Fintype.card (X.site none)

variable (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X Y : Raw (Option κ) ℂ)

omit [Nonempty κ] in
@[simp] theorem rowSize_plus : rowSize (X.plus Y) = rowSize X + rowSize Y := by
  change (Fintype.card (X.site none ⊕ Y.site none) : ℝ) = _
  rw [Fintype.card_sum,Nat.cast_add]
  rfl

omit [Nonempty κ] in
theorem rowSize_pos (hX : X.val ≠ 0) : 0 < rowSize X :=
  Nat.cast_pos.mpr ((X.hubRank_pos hX).trans_le X.hubRank_le)

omit [Nonempty κ] in
private theorem rowSize_zero (hX : X.hubRank = Fintype.card (X.site none)) (hz : X.val = 0) :
    rowSize X = 0 := by
  have he : (Raw.merge Option.isSome X).toMatrix = 0 := by
    ext i j
    exact congrFun hz _
  rw [rowSize, ← hX, Raw.hubRank, he, Matrix.rank_zero, Nat.cast_zero]

/-- Total volume relative to a common reference dimension. -/
def total (D : ℝ) : ℝ :=
  rowSize X * U.hubVolume ht hw (Placement.plane h) v X -
    Placement.excess W h * rowSize X * (Real.log (rowSize X) - Real.log D)

theorem total_empty (he : rowSize X = 0) (D : ℝ) : U.total ht hw h v X D = 0 := by
  simp [total,he]

include hd in
theorem hubLog_plus (hX : X.val ≠ 0) (hY : Y.val ≠ 0) {x y : ℝ}
    (hx : Tendsto (U.hubLog ht hw (Placement.plane h) v X) atTop (𝓝 x))
    (hy : Tendsto (U.hubLog ht hw (Placement.plane h) v Y) atTop (𝓝 y)) :
    let m := rowSize X
    let n := rowSize Y
    Tendsto (U.hubLog ht hw (Placement.plane h) v (X.plus Y)) atTop
      (𝓝 ((m*x+n*y+Placement.excess W h*((m+n)*Real.log (m+n)-m*Real.log m-n*Real.log n))/(m+n))) := by
  let C := (Placement.plane h).config
  let w := fun a => W (C a) + τ/2
  have htend : Tendsto w atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    exact ((Placement.plane h).width_lower F hw hd a ha).trans (le_add_of_nonneg_right (half_pos ht).le)
  have he : Tendsto (fun a => w a - (a+τ/2)) atTop (𝓝 (Placement.excess W h)) := by
    simpa only [w,add_sub_add_right_eq_sub] using Placement.excess_limit F hw hd h
  let p := fun (Z : Raw (Option κ) ℂ) a => Real.log (U.complexPrice ht hw (C a) v Z)
  have hp := soft_limit (x := p X) (y := p Y) (rowSize_pos X hX) (rowSize_pos Y hY) htend he hx hy
  refine hp.congr' (Eventually.of_forall fun a => ?_)
  change _ = p (X.plus Y) a - (a+τ/2)*Real.log (rowSize (X.plus Y))
  rw [rowSize_plus]
  exact congrArg (fun u => u - (a+τ/2)*Real.log (rowSize X + rowSize Y))
    (U.logPrice_plus ht hw (C a) v X Y hX hY).symm

private theorem total_drop (Z : Raw (Option κ) ℂ) (he : rowSize (X.plus Y) = rowSize Z)
    (hz : (X.val = 0 ∧ Y = Z) ∨ (Y.val = 0 ∧ X = Z)) (D : ℝ) :
    U.total ht hw h v (X.plus Y) D = U.total ht hw h v Z D := by
  have ha : U.hubLog ht hw (Placement.plane h) v (X.plus Y) =
      U.hubLog ht hw (Placement.plane h) v Z := by
    funext a
    let C := (Placement.plane h).config a
    have hn := inv_ne_zero (add_pos_of_nonneg_of_pos (hw C) (half_pos ht)).ne'
    have hp : U.complexPrice ht hw C v (X.plus Y) = U.complexPrice ht hw C v Z := by
      apply (Real.rpow_left_inj (U.complex_nonneg ht hw C v _) (U.complex_nonneg ht hw C v _) hn).mp
      rw [U.complex_direct_full]
      rcases hz with ⟨hX,rfl⟩|⟨hY,rfl⟩
      · rw [(U.complex_zero ht hw C v X).mpr hX,Real.zero_rpow hn,zero_add]
      rw [(U.complex_zero ht hw C v Y).mpr hY,Real.zero_rpow hn,add_zero]
    unfold hubLog
    unfold rowSize at he
    rw [hp,he]
  unfold total hubVolume
  rw [ha,he]

include hd in
/-- Additivity of total volume for full row rank, including zero rows. -/
theorem total_plus (hX : X.hubRank = Fintype.card (X.site none))
    (hY : Y.hubRank = Fintype.card (Y.site none)) (D : ℝ) :
    U.total ht hw h v (X.plus Y) D = U.total ht hw h v X D + U.total ht hw h v Y D := by
  by_cases hx : X.val = 0
  · have he := rowSize_zero X hX hx
    rw [U.total_empty ht hw h v X he,zero_add]
    exact U.total_drop ht hw h v X Y Y (by simp [he]) (Or.inl ⟨hx,rfl⟩) D
  by_cases hy : Y.val = 0
  · have he := rowSize_zero Y hY hy
    rw [U.total_empty ht hw h v Y he,add_zero]
    exact U.total_drop ht hw h v X Y X (by simp [he]) (Or.inr ⟨hy,rfl⟩) D
  have hv := (U.hubLog_plus ht hw hd h v X Y hx hy (U.fullRank_limit ht hw hd h v X hx hX)
    (U.fullRank_limit ht hw hd h v Y hy hY)).limUnder_eq
  have hn := (add_pos (rowSize_pos X hx) (rowSize_pos Y hy)).ne'
  unfold total
  rw [rowSize_plus,hubVolume,hv,mul_div_cancel₀ _ hn]
  ring

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Error from the reference dimension

After division by the reference dimension the correction is bounded
by the total cloud height times a function of the row ratio. This
also covers empty rows.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section

private theorem ratio_bound {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hle : x ≤ C) :
    |x * Real.log x| ≤ 1+C^2 := by
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [Real.self_sub_one_le_mul_log hx,hx,sq_nonneg C]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_self hx) hx, (sq_le_sq₀ hx hC).mpr hle]

theorem total_error {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ) {D C : ℝ}
    (hD : 0 < D) (hC : 0 ≤ C) (hm : rowSize X ≤ C*D) :
    |U.total ht hw h v X D - rowSize X * U.hubVolume ht hw (Placement.plane h) v X| / D ≤
      (∑ j, |h j|) * (1+C^2) := by
  let x := rowSize X / D
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hD.le
  have he : (U.total ht hw h v X D - rowSize X * U.hubVolume ht hw (Placement.plane h) v X) / D =
      -Placement.excess W h * (x * Real.log x) := by
    unfold total x
    by_cases hz : rowSize X = 0
    · simp [hz]
    rw [Real.log_div hz hD.ne']
    ring
  obtain ⟨hl,hu⟩ := Placement.excess_bounds F hw hd h
  have ha := congrArg abs he
  rw [abs_div, abs_of_pos hD, abs_mul, abs_neg, abs_of_nonneg hl] at ha
  rw [ha]
  exact mul_le_mul hu (ratio_bound hx hC ((div_le_iff₀ hD).mpr hm)) (abs_nonneg _) (hl.trans hu)

/-- The field, evaluation, and cloud may all vary along the filter. -/
theorem total_error_limit {α : Type*} {l : Filter α}
    {K : α → Type*} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Scaling (K i)]
    [∀ i, IsTotallyComplex (K i)] {W : α → Config ℂ → ℝ} {F : ∀ i, ModularFamily (K i) (W i)}
    {τ : α → ℝ} (U : ∀ i, Evaluation (F i) (τ i)) (ht : ∀ i, 0 < τ i)
    (hw : ∀ i C, 0 ≤ W i C) (hd : ∀ i a b, W i (Config.pair a b) = dist a b)
    {κ : α → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    (h : ∀ i, κ i → ℝ) (v : ∀ i, InfinitePlace (K i)) (X : ∀ i, Raw (Option (κ i)) ℂ)
    (D : α → ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ i in l, 0 < D i ∧ rowSize (X i) ≤ C*D i)
    (hh : Tendsto (fun i => ∑ j, |h i j|) l (𝓝 0)) :
    Tendsto (fun i => |(U i).total (ht i) (hw i) (h i) (v i) (X i) (D i) -
      rowSize (X i) * (U i).hubVolume (ht i) (hw i) (Placement.plane (h i)) (v i) (X i)| / D i)
      l (𝓝 0) := by
  have he := hh.mul_const (1+C^2)
  rw [zero_mul] at he
  exact squeeze_zero' (hb.mono fun i hi => div_nonneg (abs_nonneg _) hi.1.le)
    (hb.mono fun i hi => (U i).total_error (ht i) (hw i) (hd i) (h i) (v i) (X i) hi.1 hC hi.2) he

end
end ZilberPink.Spectrum.Adelic.Evaluation
