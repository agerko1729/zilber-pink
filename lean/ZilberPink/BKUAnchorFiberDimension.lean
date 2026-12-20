import ZilberPink.BKUAnchorFiberConjugates

/-!
# Arithmetic dimension gain for weak optima

For an input that is weakly optimal in its arithmetic envelope,
every positive Cartesian power has the same arithmetic dimension
gain as the input. The gain of the input is also bounded by the
dimension gain of every subvariety it contains.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth ProjectiveModel
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)
    {Y : Subvariety B.X}

private theorem gain_power_ge (Y : Subvariety B.X) (n : ℕ) :
    sdim (hb.envelope Y) - sdim Y ≤ sdim (powerEnvelope hb Y (n+1)) - sdim (PointExcess.power Y (n+1)) := by
  have f : (origin.power B (n+1)).M.RegularInCharts B.M Product.snd :=
    (origin.power B n).M.regular_snd B.M
  have he : f.imageClosure (PointExcess.power Y (n+1)) = Y := product_image_snd _ _
  have h := f.dimension_gain_envelope (origin.power_stable B origin_stable hb (n+1)) hb
    (fun σ t => congrArg Product.snd (origin.power_act_succ B origin_stable hb n σ t)) (PointExcess.power Y (n+1))
  rwa [he] at h

theorem optimum_sdim_powerEnvelope
    (hY : Y ∈ optima (movingSource W) (inside (hb.envelope Y : Set B.X))) (n : ℕ) :
    sdim (powerEnvelope hb Y (n+1)) = sdim (hb.envelope Y) + (n : ℤ) * sdim Y := by
  apply le_antisymm
  · induction n with
    | zero =>
      have ht : powerEnvelope hb Y 1 ≤ PointExcess.power (hb.envelope Y) 1 := by
        intro t ht
        refine ⟨mem_univ _, ?_⟩
        rw [← last_powerEnvelope hb Y 0]
        exact subset_closure ⟨t, ht, rfl⟩
      have h := (sdim_strictMono (origin.power B 1).smooth.1).monotone ht
      simpa only [sdim_power, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] using h
    | succ n ih =>
      obtain ⟨x, hx⟩ := (PointExcess.power Y (n+1)).isIrreducible.1
      have h := slice_dim (optimum_slice_powerEnvelope hb W hY (Nat.succ_pos n) hx)
      rw [truncate_powerEnvelope] at h
      change sdim (powerEnvelope hb Y (n+1+1)) - sdim (powerEnvelope hb Y (n+1)) ≤ sdim Y at h
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      omega
  have h := gain_power_ge hb Y n
  rw [sdim_power, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
  omega

/-- On weak optima the arithmetic increase in source defect on
positive powers equals the increase on the original input. -/
theorem optimum_defect_powerEnvelope
    (hY : Y ∈ optima (movingSource W) (inside (hb.envelope Y : Set B.X))) (n : ℕ) :
    (origin.joint B W (n+1)).V.data.e (powerEnvelope hb Y (n+1)) =
      W.V.data.e (hb.envelope Y) + (n : ℤ) * movingSource W Y := by
  change (origin.joint B W (n+1)).V.data.a (powerEnvelope hb Y (n+1)) - sdim (powerEnvelope hb Y (n+1)) =
    (W.V.data.a (hb.envelope Y) - sdim (hb.envelope Y)) + (n : ℤ) * (slope W Y - sdim Y)
  rw [optimum_sdim_powerEnvelope hb W hY, powerEnvelope, domain_envelope_power_succ hb]
  ring

/-- Weak optimality removes the exceptional set from the
comparison of arithmetic dimension gains. -/
theorem optimum_dimension_gain_antitone
    (hY : Y ∈ optima (movingSource W) (inside (hb.envelope Y : Set B.X)))
    {Z : Subvariety B.X} (hle : Z ≤ Y) :
    sdim (hb.envelope Y) - sdim Y ≤ sdim (hb.envelope Z) - sdim Z := by
  let A := B.product B
  let ha : A.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let T : Subvariety A.X := B.M.productVariety B.M Z Y
  have f : A.M.RegularInCharts B.M Product.fst := B.M.regular_fst B.M
  have g : A.M.RegularInCharts B.M Product.snd := B.M.regular_snd B.M
  have hf : f.imageClosure (ha.envelope T) = hb.envelope Z :=
    (f.imageClosure_envelope ha hb (fun σ t => congrArg Product.fst (B.M.act_segre B.M hb hb σ t)) T).trans
      (congrArg hb.envelope (product_image_fst Z Y))
  have hg : g.imageClosure T = Y := product_image_snd Z Y
  have hu := g.dimension_gain_envelope ha hb (fun σ t => congrArg Product.snd (B.M.act_segre B.M hb hb σ t)) T
  rw [hg, show sdim T = sdim Z + sdim Y from B.M.sdim_productVariety B.M Z Y] at hu
  let R := diagonalSlice (n := 1) (powerEnvelope hb Y 2)
  have hR : ArithmeticRelation (B := B) R := arithmetic_diagonalSlice hb (n := 1)
    ((origin.power_stable B origin_stable hb 2).envelope_defined (PointExcess.power Y 2))
  have he (x : B.X) (hx : x ∈ (Z : Set B.X)) : Y ∈ maximalMembers (inside (R x)) :=
    optimum_slice_powerEnvelope hb W hY Nat.zero_lt_one (mem_power_diagonal (hle hx) 1)
  have ht : (ha.envelope T : Set A.X) ⊆ {u | u.snd ∈ R u.fst} :=
    A.M.arithmeticClosure_minimal hR (fun u hu => (he _ hu.1).1 hu.2)
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  have hc : Y ∈ maximalMembers (inside (B.M.segreSlice B.M (ha.envelope T) x)) :=
    ⟨fun y hy => ha.le_envelope T ⟨hx, hy⟩, fun C hC => (he x hx).2 C (fun y hy => ht (hC hy))⟩
  have hm : B.M.productVariety B.M (ZilberPink.point x) Y ∈
      maximalMembers (inside (fiberIn Product.fst (ha.envelope T) x)) :=
    (B.M.sliceEmbedding_components B.M (ha.envelope T) x).subset ⟨Y, hc, rfl⟩
  have hd := f.fiber_dim hm
  rw [hf] at hd
  have hdim : sdim (ha.envelope T) - sdim (hb.envelope Z) ≤ sdim (ZilberPink.point x) + sdim Y :=
    hd.trans_eq (B.M.sdim_productVariety B.M (ZilberPink.point x) Y)
  rw [B.point_dim, zero_add] at hdim
  omega

end
end ZilberPink.Coordinates.OwnEnvelope
