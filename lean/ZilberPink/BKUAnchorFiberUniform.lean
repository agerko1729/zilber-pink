import ZilberPink.BKUAnchorFiberPower
import ZilberPink.BKUAnchorFiberConjugates
import ZilberPink.BKUAnchorOptimaFinite

/-!
# Uniformly many weak optima through each point

For a fixed arithmetic input, arithmetic optimum finiteness on
one joint power bounds the number of weak optima through any
point. The same bound includes all their field conjugates. It
does not count all the points of the base simultaneously.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)
    {A : Set B.X}

theorem subset_conjugatesThrough (S : Set (Subvariety B.X)) (x : B.X) :
    {Y ∈ S | x ∈ (Y : Set B.X)} ⊆ conjugatesThrough hb S x := by
  rintro Y ⟨hY, hx⟩
  refine ⟨hx, Y, hY, AlgEquiv.refl, SetLike.coe_injective ?_⟩
  change hb.act AlgEquiv.refl '' (Y : Set B.X) = (Y : Set B.X)
  rw [hb.act_refl]
  exact image_id _

variable (hA : Chow.DefinedOverAlgebraics B.M.chow A) {n : ℕ}
    (hn : W.V.data.a (whole B.X) ≤ (n : ℤ)) (hf : (arithmeticPowerOptima W A (n+1)).Finite)

include hA hn hf in
theorem uniform_conjugates_of_arithmetic_power :
    ∃ N : ℕ, ∀ x : B.X, (conjugatesThrough hb (optima (movingSource W) (inside A)) x).Finite ∧
      (conjugatesThrough hb (optima (movingSource W) (inside A)) x).ncard ≤ N := by
  obtain ⟨F, hF, ha, hbound, hc⟩ := finite_relations_of_arithmetic_power hb W hA hn hf
  obtain ⟨N, hN⟩ := FiberPower.bounded_biUnion
    (fun (R : B.X → Set B.X) (x : B.X) => maximalMembers (inside (R x))) hF hbound
  refine ⟨N, fun x => ?_⟩
  have hs := conjugatesThrough_subset hb ha hc x
  exact ⟨(hN x).1.subset hs, (ncard_le_ncard hs (hN x).1).trans (hN x).2⟩

include hb hA hn hf in
theorem uniform_weakOptima_of_arithmetic_power :
    ∃ N : ℕ, ∀ x : B.X, {Z ∈ optima (movingSource W) (inside A) | x ∈ (Z : Set B.X)}.Finite ∧
      {Z ∈ optima (movingSource W) (inside A) | x ∈ (Z : Set B.X)}.ncard ≤ N := by
  obtain ⟨N, hN⟩ := uniform_conjugates_of_arithmetic_power hb W hA hn hf
  refine ⟨N, fun x => ?_⟩
  have hs := subset_conjugatesThrough hb (optima (movingSource W) (inside A)) x
  exact ⟨(hN x).1.subset hs, (ncard_le_ncard hs (hN x).1).trans (hN x).2⟩

include hb hA hn hf in
theorem uniform_optima_of_arithmetic_power :
    ∃ N : ℕ, ∀ x : B.X, {Z ∈ optima W.V.data.e (inside A) | x ∈ (Z : Set B.X)}.Finite ∧
      {Z ∈ optima W.V.data.e (inside A) | x ∈ (Z : Set B.X)}.ncard ≤ N := by
  obtain ⟨N, hN⟩ := uniform_weakOptima_of_arithmetic_power hb W hA hn hf
  refine ⟨N, fun x => ?_⟩
  have hs : {Z ∈ optima W.V.data.e (inside A) | x ∈ (Z : Set B.X)} ⊆
      {Z ∈ optima (movingSource W) (inside A) | x ∈ (Z : Set B.X)} :=
    fun _ h => ⟨source_optima W _ h.1, h.2⟩
  exact ⟨(hN x).1.subset hs, (ncard_le_ncard hs (hN x).1).trans (hN x).2⟩

include hA in
theorem uniform_conjugates_of_arithmeticTest (h : RationalSweep.ArithmeticTest) :
    ∃ N : ℕ, ∀ x : B.X, (conjugatesThrough hb (optima (movingSource W) (inside A)) x).Finite ∧
      (conjugatesThrough hb (optima (movingSource W) (inside A)) x).ncard ≤ N := by
  let k := (W.V.data.a (whole B.X)).toNat
  apply uniform_conjugates_of_arithmetic_power hb W hA (n := k) (by unfold k; omega)
  have hc := B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (B.M.coordinates_pos (Classical.arbitrary B.X)) hA)
  exact RationalSweep.arithmeticTest_iff_competitors.mp h (origin.power B (k+1))
    (origin.power_stable B origin_stable hb (k+1)) _ (origin.joint B W (k+1)).V _ (isClosed_powerInput hc (k+1))

end
end ZilberPink.Coordinates.OwnEnvelope
