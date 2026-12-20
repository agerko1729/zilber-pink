import ZilberPink.BKUAnchorFiberSlices

/-!
# A weakly optimal subvariety as a component of an arithmetic fiber

Optimality is tested by moving slope minus source dimension
against strict enlargements inside the arithmetic envelope.
Each prefix in the original power determines a fiber of the
arithmetic envelope of the next power. The subvariety is a
component of every such fiber for nonempty prefixes.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth ProjectiveModel
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)
    {Y : Subvariety B.X}

theorem sdim_power (Y : Subvariety B.X) (n : ℕ) :
    sdim (PointExcess.power Y n) = (n : ℤ) * sdim Y := by
  induction n with
  | zero => exact origin_dimension.trans (zero_mul _).symm
  | succ n ih =>
    change sdim ((origin.power B n).M.productVariety B.M _ Y) = _
    rw [(origin.power B n).M.sdim_productVariety, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem last_powerEnvelope (Y : Subvariety B.X) (n : ℕ) :
    ((origin.power B n).M.regular_snd B.M).imageClosure (powerEnvelope hb Y (n+1)) = hb.envelope Y := by
  let ha := origin.power_stable B origin_stable hb n
  let f := (origin.power B n).M.regular_snd B.M
  have h (σ : ArithmeticAut) (t : (origin.power B (n+1)).X) :
      ((origin.power_stable B origin_stable hb (n+1)).act σ t).snd = hb.act σ t.snd :=
    congrArg Product.snd ((origin.power B n).M.act_segre B.M ha hb σ t)
  exact (f.imageClosure_envelope _ hb h (PointExcess.power Y (n+1))).trans
    (congrArg hb.envelope (product_image_snd (PointExcess.power Y n) Y))

theorem optimum_slice_powerEnvelope
    (hY : Y ∈ optima (movingSource W) (inside (hb.envelope Y : Set B.X)))
    {n : ℕ} (hn : 0 < n) {x : (origin.power B n).X}
    (hx : x ∈ (PointExcess.power Y n : Set (origin.power B n).X)) :
    Y ∈ maximalMembers (inside (slice (powerEnvelope hb Y (n+1)) x)) := by
  refine ⟨fun y hy => (origin.power_stable B origin_stable hb (n+1)).le_envelope _ ⟨hx, hy⟩, ?_⟩
  intro C hc hlt
  have hC : C ≤ hb.envelope Y := by
    rw [← last_powerEnvelope hb Y n]
    exact fun y hy => subset_closure ⟨Product.mk x y, hc hy, rfl⟩
  have hs := slice_slope W hc
  rw [truncate_powerEnvelope] at hs
  cases n with
  | zero => exact Nat.lt_irrefl _ hn
  | succ n =>
    unfold powerEnvelope at hs
    rw [domain_envelope_power_succ hb, domain_envelope_power_succ hb, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hs
    have hd := sdim_strictMono B.smooth.1 hlt
    have ho := hY.2 C hC hlt
    unfold movingSource at ho
    omega

theorem optimum_slice_of_arithmetic {A : Set B.X}
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hY : Y ∈ optima (movingSource W) (inside A))
    {n : ℕ} (hn : 0 < n) {x : (origin.power B n).X}
    (hx : x ∈ (PointExcess.power Y n : Set (origin.power B n).X)) :
    Y ∈ maximalMembers (inside (slice (powerEnvelope hb Y (n+1)) x)) :=
  optimum_slice_powerEnvelope hb W
    ⟨hb.le_envelope Y, fun C hC => hY.2 C (Subset.trans hC (B.M.arithmeticClosure_minimal hA hY.1))⟩ hn hx

end
end ZilberPink.Coordinates.OwnEnvelope
