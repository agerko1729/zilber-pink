import ZilberPink.Spectrum.Volumes.ChangeBasis
import ZilberPink.ThermalGathering

/-!
# Row rank and the volume at a distant hub

With all columns at the origin, the tensor restricts to and
from the diagonal of size equal to its row rank. The two
sets of linear maps have fixed operator costs. Restoring
the cloud has bounded cost as well. Consequently the row
rank determines the linear growth of the log price.

See §B1 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
noncomputable section

namespace Raw
variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type*} [Field L] (X : Raw (Option κ) L)

def hubRank := (merge Option.isSome X).toMatrix.rank

theorem hubRank_le : X.hubRank ≤ Fintype.card (X.site none) := by
  let Y := merge Option.isSome X
  let f : Y.site false → X.site none := fun y => y ⟨none,rfl⟩
  refine Y.toMatrix.rank_le_card_height.trans (Fintype.card_le_of_injective f ?_)
  intro x y h
  funext i
  rcases i with ⟨_ | i, hi⟩
  · exact h
  cases hi

theorem hubRank_pos (hX : X.val ≠ 0) : 0 < X.hubRank := by
  let Y := merge Option.isSome X
  have hy : Tensor.ofRaw Y ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hX
    exact (Tensor.nonzero_iff Y).mpr ⟨(mergeIndex Option.isSome X).symm x,hx⟩
  apply Nat.pos_of_ne_zero
  intro h
  change Y.toMatrix.rank = 0 at h
  rw [Y.matrix_class,h,Nat.cast_zero] at hy
  exact hy rfl

end Raw

namespace Adelic.Evaluation
open NumberField Filter Operator
open scoped Topology
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)

private theorem restriction_bound (v : InfinitePlace K) {X Y : Raw Bool ℂ} (h : Y.Restr X) :
    ∃ b : ℝ, ∀ a : ℝ, U.complexPrice ht hw (Config.pair (a:ℂ) 0) v Y ≤
      U.complexPrice ht hw (Config.pair (a:ℂ) 0) v X * Real.exp b := by
  obtain ⟨M,hM⟩ := h
  let m := max 1 (euclideanNorm (tensor M))
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Real.log (m^τ),fun a => ?_⟩
  rw [Real.exp_log (Real.rpow_pos_of_pos hm _)]
  exact U.complex_operator_bound ht hw (Config.pair (a:ℂ) 0) v X Y M hM hm.le
    ((complexBound_iff _ hm.le).mpr (le_max_right _ _))

variable (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ) (hX : X.val ≠ 0)
include hd hX

theorem hubLog_bounds :
    ∃ c d : ℝ, ∀ a : ℝ, 0 < a →
      let s := (a+τ/2) * (Real.log X.hubRank - Real.log (Fintype.card (X.site none)))
      s - c ≤ U.hubLog ht hw (Placement.plane h) v X a ∧
        U.hubLog ht hw (Placement.plane h) v X a ≤ s + d := by
  let A := Placement.plane h
  let Y := Raw.merge Option.isSome X
  let D : Raw Bool ℂ := Raw.diagonal X.hubRank
  have he : Y.Same D := Tensor.eq_iff.mp Y.matrix_class
  obtain ⟨c,hc⟩ := U.restriction_bound ht hw v he.2
  obtain ⟨d,hd'⟩ := U.restriction_bound ht hw v he.1
  let b := ∑ i, dist (A.cloud i) 0 * Real.log (Fintype.card (X.site (some i)))
  refine ⟨b+c,d+b,fun a ha => ?_⟩
  let C := Config.pair (a:ℂ) 0
  let x := C.point ∘ (Option.isSome : Option κ → Bool)
  let P := U.complexPrice ht hw (A.config a) v X
  let Q := U.complexPrice ht hw C v D
  have hb : ∑ i, dist (A.site a i) (x i) * Real.log (Fintype.card (X.site i)) = b := by
    rw [Fintype.sum_option]
    change dist (a:ℂ) (a:ℂ) * _ + b = b
    rw [dist_self,zero_mul,zero_add]
  have hu := U.complex_move ht hw v hd x (A.site a) X
  have hl := U.complex_move ht hw v hd (A.site a) x X
  simp_rw [dist_comm (x _) (A.site a _)] at hl
  rw [hb,U.complex_place ht hw C v (D:=Config.of x) Option.isSome rfl] at hl hu
  have hlo : Q ≤ P * Real.exp (b+c) := by
    rw [Real.exp_add,← mul_assoc]
    exact (hc a).trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)
  have hup : P ≤ Q * Real.exp (d+b) := by
    rw [Real.exp_add,← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_right (hd' a) (Real.exp_pos _).le)
  have hr := X.hubRank_pos hX
  have hQ : Q = (X.hubRank:ℝ)^(a+τ/2) := by
    unfold Q D C
    rw [U.complex_diagonal ht hw _ v _ hr,hd,dist_zero_right,Complex.norm_real,
      Real.norm_of_nonneg ha.le]
  have hpos : 0 < P := U.complex_pos ht hw (A.config a) v hX
  have hpos' : 0 < Q := by rw [hQ]; positivity
  have h₁ := Real.log_le_log hpos' hlo
  have h₂ := Real.log_le_log hpos hup
  rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _),Real.log_exp] at h₁
  rw [Real.log_mul hpos'.ne' (Real.exp_ne_zero _),Real.log_exp] at h₂
  rw [hQ,Real.log_rpow (Nat.cast_pos.mpr hr)] at h₁ h₂
  unfold P A at h₁ h₂
  dsimp only [hubLog]
  constructor <;> linarith only [h₁,h₂]

theorem fullRank_limit (hr : X.hubRank = Fintype.card (X.site none)) :
    Tendsto (U.hubLog ht hw (Placement.plane h) v X) atTop
      (𝓝 (U.hubVolume ht hw (Placement.plane h) v X)) := by
  let L := U.hubLog ht hw (Placement.plane h) v X
  obtain ⟨c,d,hb⟩ := U.hubLog_bounds ht hw hd h v X hX
  simp only [hr,sub_self,mul_zero,zero_sub] at hb
  obtain ⟨f,hf⟩ := Thermal.exists_volume (fun a (_ : Unit) => L a)
    (fun ha hab _ => U.hubLog_mono ht hw hd (Placement.plane h) v X ha hab)
    (fun _ => ⟨-c,fun a ha => (hb a ha).1⟩)
  change Tendsto L atTop (𝓝 (limUnder atTop L))
  rw [(hf ()).limUnder_eq]
  exact hf ()

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Loss of row rank at the hub

The growth coefficient is the logarithm of the row rank.
When the rank drops, the subtraction for the full row
dimension sends the normalized price to minus infinity.
Thus finite log volume in §B1 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, requires full row rank.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ) (hX : X.val ≠ 0)
include hd hX

theorem rankDrop_limit (hr : X.hubRank < Fintype.card (X.site none)) :
    Tendsto (U.hubLog ht hw (Placement.plane h) v X) atTop atBot := by
  obtain ⟨_,d,hb⟩ := U.hubLog_bounds ht hw hd h v X hX
  let r := Real.log (Fintype.card (X.site none)) - Real.log X.hubRank
  have hp : 0 < r := sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr (X.hubRank_pos hX)) (Nat.cast_lt.mpr hr))
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ((d-b)/r)] with a ha he
  have hc := (div_le_iff₀ hp).mp he
  have hm := mul_nonneg ht.le hp.le
  dsimp only [r] at hc hm
  linarith only [(hb a ha).2, hc, hm]

theorem hubLog_finite_iff :
    (∃ c, Tendsto (U.hubLog ht hw (Placement.plane h) v X) atTop (𝓝 c)) ↔
      X.hubRank = Fintype.card (X.site none) := by
  constructor
  · rintro ⟨c,hc⟩
    by_contra hn
    have hb := U.rankDrop_limit ht hw hd h v X hX (lt_of_le_of_ne X.hubRank_le hn)
    exact (sub_lt_self c zero_lt_one).not_ge (le_of_tendsto hc (hb.eventually (eventually_le_atBot (c-1))))
  exact fun hr => ⟨_,U.fullRank_limit ht hw hd h v X hX hr⟩

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Vertical displacement of the hub

The bounded vertical shift has vanishing cost when compared at
horizontal positions differing by half or twice the hub distance.
See OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §B1.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ) (hX : X.val ≠ 0)

def raisedSite (u a : ℝ) : Option κ → ℂ :=
  Option.rec ⟨a,u⟩ (fun j => ⟨0,h j⟩)

def raisedLog (u a : ℝ) :=
  Real.log (U.complexPrice ht hw (Config.of (raisedSite h u a)) v X) -
    (a+τ/2)*Real.log (Fintype.card (X.site none))

local notation "L" => U.raisedLog ht hw h v X
local notation "d" => Real.log (Fintype.card (X.site none))
include hd hX

private theorem double_hub (u w a : ℝ) (ha : 0 < a) :
    L u (2*a) ≤ L w a + (u-w)^2*d/(2*a) := by
  let f := raisedSite h u (2*a)
  let g := raisedSite h w a
  have he : ∑ j, dist (f j) (g j) * Real.log (Fintype.card (X.site j)) =
      Real.sqrt (a^2+(u-w)^2)*d := by
    simp only [Fintype.sum_option,f,g,raisedSite,dist_self,zero_mul,Finset.sum_const_zero,add_zero]
    rw [dist_eq_norm,Complex.norm_def]
    change Real.sqrt ((2*a-a)*(2*a-a)+(u-w)*(u-w))*d = _
    ring_nf
  have hu := U.complex_move ht hw v hd g f X
  rw [he] at hu
  have hl := Real.log_le_log (U.complex_pos ht hw (Config.of f) v hX) hu
  rw [Real.log_mul (U.complex_pos ht hw (Config.of g) v hX).ne' (Real.exp_ne_zero _),
    Real.log_exp] at hl
  have hh : (Real.sqrt (a^2+(u-w)^2)-a)*d ≤ (u-w)^2*d/(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (Thermal.extra_distance ha (u-w))
      (Real.log_natCast_nonneg (Fintype.card (X.site none)))]
  unfold raisedLog
  dsimp only [f,g] at hl
  linarith only [hl,hh]

theorem raisedLog_limit {c : ℝ} (hc : Tendsto (U.hubLog ht hw (Placement.plane h) v X) atTop (𝓝 c))
    (u : ℝ) : Tendsto (L u) atTop (𝓝 c) := by
  change Tendsto (L 0) atTop (𝓝 c) at hc
  have h₂ : Tendsto (fun a : ℝ => 2*a) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hh : Tendsto (fun a : ℝ => a/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  let e (a : ℝ) := u^2*d/(2*a)
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop h₂
  have hl := (hc.comp h₂).sub he
  have hu := (hc.comp hh).add (he.comp hh)
  simp only [sub_zero,add_zero] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    have hb := U.double_hub ht hw hd h v X hX 0 u a ha
    rw [zero_sub,neg_sq] at hb
    exact sub_le_iff_le_add.mpr hb
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  have hb := U.double_hub ht hw hd h v X hX u 0 (a/2) (half_pos ha)
  change L u a ≤ L 0 (a/2) + u^2*d/(2*(a/2))
  simpa only [show 2*(a/2) = a by ring,sub_zero] using hb

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Extended log volume

Following §B1 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*, take the decreasing limit of the normalized
log prices. Using extended logarithms at every hub includes the
zero tensor and gives upper semicontinuity across changes in rank.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ)

def extendedHub (n : ℕ) : EReal :=
  U.complexLogPrice ht hw ((Placement.plane h).config ((n:ℝ)+1)) v X -
    ((((n:ℝ)+1+τ/2) * Real.log (Fintype.card (X.site none)) : ℝ) : EReal)

def extendedVolume : EReal := ⨅ n, U.extendedHub ht hw h v X n

local notation "L" => U.extendedHub ht hw h v
local notation "V" => U.extendedVolume ht hw h v

theorem extendedHub_le (n : ℕ) (b : ℝ) :
    L X n ≤ (b:EReal) ↔ U.complexLogPrice ht hw ((Placement.plane h).config ((n:ℝ)+1)) v X ≤
      ((b + ((n:ℝ)+1+τ/2) * Real.log (Fintype.card (X.site none)) : ℝ) : EReal) := by
  rw [extendedHub, EReal.coe_add]
  exact EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

theorem extendedHub_of_ne_zero (hX : X.val ≠ 0) (n : ℕ) :
    L X n = (U.hubLog ht hw (Placement.plane h) v X ((n:ℝ)+1) : EReal) := by
  rw [extendedHub, complexLogPrice, hubLog, EReal.coe_sub,
    ENNReal.log_ofReal_of_pos (U.complex_pos ht hw _ v hX)]

theorem extendedHub_zero (hX : X.val = 0) (n : ℕ) : L X n = ⊥ := by
  rw [extendedHub, (U.complexLogPrice_eq_bot ht hw ((Placement.plane h).config ((n:ℝ)+1)) v X).mpr hX, EReal.bot_sub]

theorem extendedVolume_zero (hX : X.val = 0) : V X = ⊥ := by
  simp only [extendedVolume, U.extendedHub_zero ht hw h v X hX, iInf_const]

private theorem continuous_sub_real (c : ℝ) : Continuous (fun x : EReal => x - (c:EReal)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ha := EReal.continuousAt_add (p := (x,((-c:ℝ):EReal)))
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  exact ha.comp (f := fun z : EReal => (z,((-c:ℝ):EReal))) (x := x)
    (continuousAt_id.prodMk continuousAt_const)

theorem extendedHub_continuous (n : ℕ) :
    Continuous (fun x : X.Index → ℂ => L (X.replace x) n) :=
  (continuous_sub_real (((n:ℝ)+1+τ/2) * Real.log (Fintype.card (X.site none)))).comp
    (U.complexLogPrice_continuous ht hw ((Placement.plane h).config ((n:ℝ)+1)) v X)

theorem extendedVolume_upperSemicontinuous :
    UpperSemicontinuous (fun x : X.Index → ℂ => V (X.replace x)) :=
  upperSemicontinuous_iInf (fun n => (U.extendedHub_continuous ht hw h v X n).upperSemicontinuous)

include hd in
theorem extendedHub_antitone : Antitone (L X) := by
  intro n m hnm
  by_cases hz : X.val = 0
  · rw [U.extendedHub_zero ht hw h v X hz, U.extendedHub_zero ht hw h v X hz]
  simp only [U.extendedHub_of_ne_zero ht hw h v X hz, EReal.coe_le_coe_iff]
  exact U.hubLog_mono ht hw hd (Placement.plane h) v X (by positivity) (by gcongr)

include hd in
theorem extendedHub_limit : Tendsto (L X) atTop (𝓝 (V X)) :=
  tendsto_atTop_iInf (U.extendedHub_antitone ht hw hd h v X)

private theorem integerHubs : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

include hd

theorem extendedVolume_fullRank (hX : X.val ≠ 0) (hr : X.hubRank = Fintype.card (X.site none)) :
    V X = (U.hubVolume ht hw (Placement.plane h) v X : EReal) := by
  refine tendsto_nhds_unique (U.extendedHub_limit ht hw hd h v X) ?_
  rw [funext (U.extendedHub_of_ne_zero ht hw h v X hX)]
  exact EReal.tendsto_coe.mpr ((U.fullRank_limit ht hw hd h v X hX hr).comp integerHubs)

theorem extendedVolume_rankDrop (hr : X.hubRank < Fintype.card (X.site none)) : V X = ⊥ := by
  by_cases hz : X.val = 0
  · exact U.extendedVolume_zero ht hw h v X hz
  refine tendsto_nhds_unique (U.extendedHub_limit ht hw hd h v X) ?_
  rw [funext (U.extendedHub_of_ne_zero ht hw h v X hz)]
  exact EReal.tendsto_coe_atBot.comp ((U.rankDrop_limit ht hw hd h v X hz hr).comp integerHubs)

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Harmonic comparison for the volume of a generating tensor

Normalized log prices at the positive integer hubs decrease
to the extended volume. On the circle a strict continuous
majorant bounds a single finite-hub price everywhere, by
compactness. The disk principle for that price gives the
comparison for the volume, including at losses of row rank.

See §§A9 and B1 of OpenAI, *Adelic comparison for tensors
and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Metric NumberField InnerProductSpace
noncomputable section

private theorem common_hub (p : ℕ → ℂ → EReal) (g : ℂ → ℝ)
    (hp : ∀ n, ContinuousOn (p n) (closedBall 0 1))
    (ha : ∀ z, Antitone (fun n => p n z)) (hg : ContinuousOn g (closedBall 0 1))
    (hb : ∀ z, ‖z‖ = 1 → (⨅ n, p n z) < (g z : EReal)) :
    ∃ n, ∀ z, ‖z‖ = 1 → p n z < (g z : EReal) := by
  let S := sphere (0:ℂ) 1
  let O (n : ℕ) := {z : S | p n z < (g z : EReal)}
  have ho n : IsOpen (O n) := isOpen_lt ((hp n).mono sphere_subset_closedBall).restrict
    (continuous_coe_real_ereal.comp (hg.mono sphere_subset_closedBall).restrict)
  have hm : Monotone O := fun _ _ h z hz => lt_of_le_of_lt (ha z h) hz
  have hu : Set.univ ⊆ ⋃ n, O n := by
    intro z _
    exact Set.mem_iUnion.mpr (iInf_lt_iff.mp (hb z (mem_sphere_zero_iff_norm.mp z.property)))
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover O ho hu hm.directed_le
  exact ⟨n,fun z hz => hn (Set.mem_univ (⟨z,mem_sphere_zero_iff_norm.mpr hz⟩ : S))⟩

private theorem disk_iInf (p : ℕ → ℂ → EReal) (g : ℂ → ℝ) (w : ℂ)
    (hp : ∀ n, ContinuousOn (p n) (closedBall 0 1)) (ha : ∀ z, Antitone (fun n => p n z))
    (hg : ContinuousOn g (closedBall 0 1)) (hb : ∀ z, ‖z‖ = 1 → (⨅ n, p n z) ≤ (g z : EReal))
    (hm : ∀ (n : ℕ) (d : ℝ), (∀ z, ‖z‖ = 1 → p n z ≤ ((g z + d : ℝ) : EReal)) →
      p n w ≤ ((g w + d : ℝ) : EReal)) :
    (⨅ n, p n w) ≤ (g w : EReal) := by
  by_contra! h
  obtain ⟨b,hl,hu⟩ := EReal.exists_between_coe_real h
  let d := b - g w
  have hd : 0 < d := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hl)
  obtain ⟨n,hn⟩ := common_hub p (fun z => g z + d) hp ha (hg.add continuousOn_const)
    (fun z hz => (hb z hz).trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right _ hd)))
  have hh := hm n d (fun z hz => (hn z hz).le)
  rw [show g w + d = b by unfold d; ring] at hh
  exact hu.not_ge ((iInf_le _ n).trans hh)

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ)

include hd in
/-- A harmonic majorant on the boundary dominates the normalized
log volume throughout a holomorphic disk of coefficient arrays. -/
theorem extendedVolume_harmonic (f : X.Index → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1))
    (g : ℂ → ℝ) (hg : HarmonicOnNhd g (ball 0 1)) (hg' : ContinuousOn g (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      U.extendedVolume ht hw h v (X.replace (fun i => f i z)) ≤ (g z : EReal))
    {w : ℂ} (hm : ‖w‖ ≤ 1) :
    U.extendedVolume ht hw h v (X.replace (fun i => f i w)) ≤ (g w : EReal) := by
  let Y (z : ℂ) := X.replace (fun i => f i z)
  let p n z := U.extendedHub ht hw h v (Y z) n
  have hp n : ContinuousOn (p n) (closedBall 0 1) :=
    (U.extendedHub_continuous ht hw h v X n).comp_continuousOn (continuousOn_pi.mpr hc)
  refine disk_iInf p g w hp (fun z => U.extendedHub_antitone ht hw hd h v (Y z)) hg' hb ?_
  intro n d hu
  let b := ((n:ℝ)+1+τ/2) * Real.log (Fintype.card (X.site none))
  apply (U.extendedHub_le ht hw h v (Y w) n _).mpr
  exact U.logPrice_harmonic ht hw ((Placement.plane h).config ((n:ℝ)+1)) v X f hf hc
    (fun z => g z + d + b) ((hg.add (harmonicOnNhd_const d)).add (harmonicOnNhd_const b))
    ((hg'.add continuousOn_const).add continuousOn_const)
    (fun z hz => (U.extendedHub_le ht hw h v (Y z) n _).mp (hu z hz)) hm

end
end ZilberPink.Spectrum.Adelic.Evaluation
