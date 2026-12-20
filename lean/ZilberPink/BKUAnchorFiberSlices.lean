import ZilberPink.BKUAnchorFiberRanks
import ZilberPink.SPSliceComponents

/-!
# The increase of joint defect across one slot

On every last-slot component, moving orbit dimension bounds the
rank increment from below and component dimension bounds the
dimension increment from above. The prefix need not be generic.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth ProjectiveModel
noncomputable section

variable {B : ModelObj} {n : ℕ}

def truncate (T : Subvariety (origin.power B (n+1)).X) : Subvariety (origin.power B n).X :=
  ((origin.power B n).M.regular_fst B.M).imageClosure T

def slice (T : Subvariety (origin.power B (n+1)).X) (x : (origin.power B n).X) : Set B.X :=
  (origin.power B n).M.segreSlice B.M T x

theorem isClosed_slice (T : Subvariety (origin.power B (n+1)).X) (x : (origin.power B n).X) :
    IsClosed (slice T x) :=
  T.isClosed.preimage ((origin.power B n).M.regular_mk_left B.M x).continuous

theorem truncate_mono : Monotone (truncate (B := B) (n := n)) :=
  fun _ _ h => closure_mono (image_mono h)

theorem truncate_power (Y : Subvariety B.X) (n : ℕ) :
    truncate (PointExcess.power Y (n+1)) = PointExcess.power Y n :=
  product_image_fst _ _

def powerEnvelope (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X) (n : ℕ) :
    Subvariety (origin.power B n).X :=
  (origin.power_stable B origin_stable hb n).envelope (PointExcess.power Y n)

theorem truncate_powerEnvelope (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X) (n : ℕ) :
    truncate (powerEnvelope hb Y (n+1)) = powerEnvelope hb Y n := by
  let ha := origin.power_stable B origin_stable hb n
  let hf := (origin.power B n).M.regular_fst B.M
  have h (σ : ArithmeticAut) (t : (origin.power B (n+1)).X) :
      ((origin.power_stable B origin_stable hb (n+1)).act σ t).fst = ha.act σ t.fst :=
    congrArg Product.fst ((origin.power B n).M.act_segre B.M ha hb σ t)
  exact (hf.imageClosure_envelope _ ha h (PointExcess.power Y (n+1))).trans
    (congrArg ha.envelope (truncate_power Y n))

theorem slice_dim {T : Subvariety (origin.power B (n+1)).X} {x : (origin.power B n).X}
    {C : Subvariety B.X} (hc : C ∈ maximalMembers (inside (slice T x))) :
    sdim T - sdim (truncate T) ≤ sdim C := by
  let M := (origin.power B n).M
  have hm : M.productVariety B.M (ZilberPink.point x) C ∈
      maximalMembers (inside (fiberIn Product.fst T x)) :=
    (M.sliceEmbedding_components B.M T x).subset ⟨C, hc, rfl⟩
  have hd := (M.regular_fst B.M).fiber_dim hm
  rw [M.sdim_productVariety, (origin.power B n).point_dim, zero_add] at hd
  exact hd

variable {w : ℤ} (W : WeightedVariation B.M w)

theorem slice_slope {T : Subvariety (origin.power B (n+1)).X} {x : (origin.power B n).X}
    {C : Subvariety B.X} (hc : C ∈ inside (slice T x)) :
    slope W C ≤ (origin.joint B W (n+1)).V.data.a T - (origin.joint B W n).V.data.a (truncate T) := by
  let L := (origin.pack B n x).2
  obtain ⟨y, hy, he⟩ := width_attained W C C.isIrreducible.1 L
  have hl := (slope_le_width W C C.isIrreducible.1 L).trans_eq he.symm
  let t : (origin.power B (n+1)).X := Product.mk x y
  have f : (origin.power B (n+1)).M.RegularInCharts (origin.power B n).M Product.fst :=
    (origin.power B n).M.regular_fst B.M
  have hq : (origin.joint B W (n+1)).V.LocalHodgeQuotient ((origin.joint B W n).V.pullback f) := by
    rw [origin.joint_succ]
    let A := WeightedVariation.pullback ((origin.power B n).M.regular_snd B.M) W
    let Q := WeightedVariation.pullback f (origin.joint B W n)
    exact A.V.directSum_quotient_right Q.V (A.weight.trans Q.weight.symm)
  have h := hq.increment_imageClosure (origin.power B (n+1)).smooth (origin.power B n).smooth
    (show ZilberPink.point t ≤ T from singleton_subset_iff.mpr (hc hy))
  have hp : f.imageClosure (ZilberPink.point t) = ZilberPink.point x := by
    apply SetLike.coe_injective
    let p : (origin.power B (n+1)).X → (origin.power B n).X := Product.fst
    change closure (p '' {t}) = {x}
    exact (congrArg closure (show p '' {t} = {x} from image_singleton)).trans isClosed_singleton.closure_eq
  rw [hp, Variation.domain_point, Variation.domain_point, joint_point_size, joint_point_size] at h
  exact hl.trans h

theorem slice_movingSource {T : Subvariety (origin.power B (n+1)).X} {x : (origin.power B n).X}
    {C : Subvariety B.X} (hc : C ∈ maximalMembers (inside (slice T x))) :
    movingSource W C ≤ (origin.joint B W (n+1)).V.data.e T - (origin.joint B W n).V.data.e (truncate T) := by
  have ha := slice_slope W hc.1
  have hd := slice_dim hc
  change slope W C - sdim C ≤ ((origin.joint B W (n+1)).V.data.a T - sdim T) -
    ((origin.joint B W n).V.data.a (truncate T) - sdim (truncate T))
  omega

end
end ZilberPink.Coordinates.OwnEnvelope
