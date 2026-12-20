import ZilberPink.BKUAnchorFiberEnvelope
import ZilberPink.BKUAnchorFiberPrefix
import ZilberPink.BKUAnchorOptima

/-!
# Arithmetic competitors on one power control weak optima through a point

The arity can be chosen to be one greater than the generic orbit
dimension on the base. Only arithmetic competitors in that power
are used. The conclusion presents weak optima as components of
fibers through their points. It does not bound the number of all
optima in the input.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)

theorem defect_powerEnvelope_le (Z : Subvariety B.X) (n : ℕ) :
    (origin.joint B W (n+1)).V.data.e (powerEnvelope hb Z (n+1)) ≤
      ((n : ℤ) + 1) * movingSource W Z + (W.V.data.a (hb.envelope Z) - slope W Z) := by
  have hd := (sdim_strictMono (origin.power B (n+1)).smooth.1).monotone
    ((origin.power_stable B origin_stable hb (n+1)).le_envelope (PointExcess.power Z (n+1)))
  rw [sdim_power, Nat.cast_add, Nat.cast_one] at hd
  change _ ≤ sdim (powerEnvelope hb Z (n+1)) at hd
  change (origin.joint B W (n+1)).V.data.a (powerEnvelope hb Z (n+1)) -
    sdim (powerEnvelope hb Z (n+1)) ≤ _
  rw [show (origin.joint B W (n+1)).V.data.a (powerEnvelope hb Z (n+1)) = _
    from domain_envelope_power_succ hb W Z n]
  unfold movingSource
  calc
    _ ≤ W.V.data.a (hb.envelope Z) + (n : ℤ) * slope W Z - ((n : ℤ) + 1) * sdim Z := sub_le_sub_left hd _
    _ = _ := by ring

def arithmeticPowerOptima (A : Set B.X) (n : ℕ) : Set (Subvariety (origin.power B n).X) :=
  optima (origin.joint B W n).V.data.e ((origin.power B n).M.arithmeticInside (powerInput B A n))

variable {A : Set B.X} (hA : Chow.DefinedOverAlgebraics B.M.chow A)

include hA in
theorem exists_arithmetic_optimum_above_power {Z : Subvariety B.X} (hZ : Z ∈ inside A) (n : ℕ) :
    ∃ T ∈ arithmeticPowerOptima W A n, powerEnvelope hb Z n ≤ T ∧
      (origin.joint B W n).V.data.e T ≤ (origin.joint B W n).V.data.e (powerEnvelope hb Z n) := by
  let D := origin.power B n
  have hu : PointExcess.power Z n ∈ inside (powerInput B A n) := by
    intro t ht
    exact fun y hy => hZ ((mem_power_pack Z n t).mp ht y hy)
  have hv : powerEnvelope hb Z n ∈ D.M.arithmeticInside (powerInput B A n) :=
    ⟨D.M.arithmeticClosure_minimal (powerInput_defined hb hA n) hu,
      (origin.power_stable B origin_stable hb n).envelope_defined _⟩
  have hm := sdim_strictMono D.smooth.1
  exact exists_optimal_above sdim _ _ (sdim (whole D.X))
    (fun T _ => hm.monotone (le_whole T)) (fun _ _ _ _ ht => hm ht) hv

include hA in
theorem exists_arithmetic_slices {Z : Subvariety B.X} (hZ : Z ∈ optima (movingSource W) (inside A))
    {n : ℕ} (hn : W.V.data.a (hb.envelope Z) - slope W Z ≤ (n : ℤ)) :
    ∃ T ∈ arithmeticPowerOptima W A (n+1), powerEnvelope hb Z (n+1) ≤ T ∧
      ∀ x ∈ (Z : Set B.X), ∃ F ∈ relations (n+1) T, Z ∈ maximalMembers (inside (F x)) := by
  obtain ⟨T, hT, hle, hd⟩ := exists_arithmetic_optimum_above_power hb W hA hZ.1 (n+1)
  refine ⟨T, hT, hle, fun x hx => ?_⟩
  by_contra! hf
  have hc := B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos x) hA)
  have hl := defect_lower_of_no_slice W hc hZ hx (n+1) T hT.1.1
    (((origin.power_stable B origin_stable hb (n+1)).le_envelope _).trans hle) hf
  have hu := hd.trans (defect_powerEnvelope_le hb W Z n)
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hl
  omega

include hb hA in
theorem finite_relations_of_arithmetic_power {n : ℕ} (hn : W.V.data.a (whole B.X) ≤ (n : ℤ))
    (hf : (arithmeticPowerOptima W A (n+1)).Finite) :
    ∃ F : Set (B.X → Set B.X), F.Finite ∧ (∀ R ∈ F, ArithmeticRelation (B := B) R) ∧
      (∀ R ∈ F, ∃ N : ℕ, ∀ x,
        (maximalMembers (inside (R x))).Finite ∧ (maximalMembers (inside (R x))).ncard ≤ N) ∧
      ∀ Z ∈ optima (movingSource W) (inside A), ∀ x ∈ (Z : Set B.X),
        ∃ R ∈ F, Z ∈ maximalMembers (inside (R x)) := by
  let F := ⋃ T ∈ arithmeticPowerOptima W A (n+1), relations (n+1) T
  refine ⟨F, hf.biUnion (fun T _ => finite_relations (n+1) T), ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨T, hT, ht⟩ := mem_iUnion₂.mp hR
    exact arithmetic_relations hb _ T hT.1.2 R ht
  · intro R hR
    obtain ⟨T, _, ht⟩ := mem_iUnion₂.mp hR
    exact bounded_relations _ T R ht
  intro Z hZ x hx
  have hs := slope_nonneg W Z Z.isIrreducible.1
  have hm := W.V.domain_mono (le_whole (hb.envelope Z))
  obtain ⟨T, hT, _, h⟩ := exists_arithmetic_slices hb W hA hZ (n := n) (by omega)
  obtain ⟨R, hR, hr⟩ := h x hx
  exact ⟨R, mem_iUnion₂.mpr ⟨T, hT, hR⟩, hr⟩

end
end ZilberPink.Coordinates.OwnEnvelope
