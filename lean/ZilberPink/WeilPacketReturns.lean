import ZilberPink.WeilPacketLift
import ZilberPink.WeilPacketGrowth

/-!
# Comparing arithmetic residues with varying geometric traces

For every selected embedding and short word, one may choose
an independent marked plane, Hodge system and geometric
word. Only the rank and the indicated costs are uniform.
The existence and frequency of these comparisons are hypotheses.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Filter GaloisPacket Trace.ShortWords Energy.Characters

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {d r : ℕ} {M : ProjectiveModel X d}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    (hs : M.Smooth) (V : Variation M r) (S : Set (M.Loops x))

def HodgeReadings (s k n : ℕ) : Prop :=
  let m := precision S r n
  let A := hG.traceField hx hs V m
  ∃ (L : SubfieldQ) (_ : FiniteDimensional ℚ L) (hL : A.K ≤ L) (U : Set (L →+* ℂ)),
    (packet (A.le.trans hL) 1).ncard ≤ 2^n*U.ncard ∧
    ∀ σ ∈ U, ∃ g : hG.galoisGroup hx,
      σ.comp (IntermediateField.inclusion hL).toRingHom = embedding A.K (hG.inclusion hx g) ∧
      ∀ a ∈ Energy.tests S (2*r^2), ∃ t : ℤ, HodgeReading s k t ∧
        translated (V.integerPiMatrices x) (hG.galoisAction hx) m g (Trace.eta _ a) = (t : ZMod (2^m))

theorem finiteTrace_of_hodgeReadings (hS : S.Finite) (hg : Submonoid.closure S = ⊤) (s : ℕ)
    (h : ∃ᶠ n in atTop, ∃ k : ℕ, (k+1)^5 ≤ n ∧ hG.HodgeReadings hx hs V S s k n) : hG.FiniteTrace hx V := by
  obtain ⟨N,hN⟩ := exists_hodgeReading_bound s
  apply (hG.finiteTrace_iff_packetPasses hx hs V hS hg).mpr
  refine (h.and_eventually (eventually_ge_atTop (N^5))).mono ?_
  rintro n ⟨⟨k,hk,L,hi,hL,U,hu,hg'⟩,hn⟩
  letI := hi
  have he : N*(k+1)^4 ≤ n := by
    rcases le_total N (k+1) with ha | ha
    · rw [show (k+1)^5 = (k+1)*(k+1)^4 from pow_succ' _ 4] at hk
      exact (Nat.mul_le_mul_right _ ha).trans hk
    rw [show N^5 = N*N^4 from pow_succ' _ 4] at hn
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 4)).trans hn
  apply hG.packetPasses_of_lifts hx hs V S n L hL U hu
  intro σ hσ
  obtain ⟨g,hh,ht⟩ := hg' σ hσ
  refine ⟨g,hh,fun a ha => ?_⟩
  obtain ⟨t,hv,heq⟩ := ht a ha
  exact ⟨t,(hN k t hv).trans (pow_le_pow_right₀ (by norm_num) he),heq⟩

theorem hasAdjoint_of_hodgeReadings {hs : M.Smooth} {V : Variation M r} (D : V.MonodromySplit hs x)
    (hS : S.Finite) (hg : Submonoid.closure S = ⊤) (s : ℕ)
    (h : ∃ᶠ n in atTop, ∃ k : ℕ, (k+1)^5 ≤ n ∧ hG.HodgeReadings hx hs D.moving.variation S s k n) :
    hG.HasAdjoint hx D :=
  (hG.hasAdjoint_iff hx D).mpr (hG.finiteTrace_of_hodgeReadings hx hs D.moving.variation S hS hg s h)

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
