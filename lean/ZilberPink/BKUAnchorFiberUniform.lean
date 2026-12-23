import ZilberPink.BKUAnchorFiberPower
import ZilberPink.BKUAnchorFiberConjugates
import ZilberPink.BKUAnchorOptima
import ZilberPink.CMHeightOptimal
import ZilberPink.RationalSweepWhole

/-!
# Uniformly many weak optima through each point

For a fixed arithmetic input, arithmetic optimum finiteness on
one joint power bounds the number of weak optima through any
point. The same bound includes all their field conjugates. It
does not count all the points of the base simultaneously.
-/

/-!
## Testing arithmetic finiteness using complex optima

For a fixed variation on a stable model, the arithmetic competitor
test on every closed input is equivalent to counting arithmetic
complex optima on irreducible arithmetic inputs alone.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace CMSweep

variable {B : ModelObj} {r : ℕ}

theorem arithmeticCompetitors_iff_complex (hb : B.M.StableOverAlgebraics) (V : Variation B.M r) :
    ArithmeticCompetitors V ↔ ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)}.Finite := by
  constructor
  · intro h Y hY
    rw [← V.arithmetic_optima_eq hb hY]
    exact h _ Y.isClosed
  intro h A hA
  obtain ⟨F,hF,hsub,hcover⟩ := hb.finite_arithmetic_components hA
  let U := fun Y : Subvariety B.X => optima V.data.e (B.M.arithmeticInside (Y : Set B.X))
  have hf : (⋃ Y ∈ F, U Y).Finite := by
    refine hF.biUnion fun Y hY => ?_
    unfold U
    rw [V.arithmetic_optima_eq hb (hsub hY).2]
    exact h Y (hsub hY).2
  apply hf.subset
  intro Z hZ
  obtain ⟨Y,hY,hle⟩ := hcover Z hZ.1
  refine mem_iUnion₂.mpr ⟨Y,hY,⟨hle,hZ.1.2⟩,?_⟩
  exact fun T hT => hZ.2 T ⟨hT.1.trans (hsub hY).1,hT.2⟩

end CMSweep

theorem RationalSweep.arithmeticTest_iff_complex :
    RationalSweep.ArithmeticTest ↔ ∀ B : ModelObj, B.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation B.M r) (Y : Subvariety B.X), Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
        {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)}.Finite := by
  rw [RationalSweep.arithmeticTest_iff_competitors]
  exact ⟨fun h B hb r V => (CMSweep.arithmeticCompetitors_iff_complex hb V).mp (h B hb r V),
    fun h B hb r V => (CMSweep.arithmeticCompetitors_iff_complex hb V).mpr (h B hb r V)⟩

end
end ZilberPink.Coordinates

/-! ## Bounding optima and their conjugates -/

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
