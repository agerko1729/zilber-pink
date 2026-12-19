import ZilberPink.WeilPacketReadings
import ZilberPink.WeilReturnArithmetic
import ZilberPink.WeilReturnUniform

/-!
# A finite embedding test on pointed arithmetic curves

The number fields, packets and readings are unconditional.
The lower bound for the frequency of small trace values is
the arithmetic hypothesis. The threshold for the uniform
comparison is not computed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Filter GaloisPacket Trace.ShortWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {d r : ℕ} {M : ProjectiveModel X d}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    (hs : M.Smooth) (V : Variation M r)

def traceField (m : ℕ) : TraceField (V.integerPiMatrices x) (hG.galoisAction hx) (hG.inclusion hx) m := by
  apply Classical.choice
  have ho := (RiemannCover.isOpen_galoisGroup hG.punctures (hG.planePoint_algebraic hx)).isOpenMap_subtype_val
  obtain ⟨S,hS,hg⟩ := M.finite_alphabet hs (M.point x)
  exact exists_traceField _ _ _ _ (Subtype.val_injective.comp Subtype.val_injective)
    (ho.comp (hG.isOpen_galoisGroup hx).isOpenMap_subtype_val) (hG.continuous_galoisAction_apply hx)
    (fun y => (hG.continuous_galoisAction hx).comp (f := fun g => (g,y)) (continuous_id.prodMk continuous_const))
    hg hS

def PacketPasses (S : Set (M.Loops x)) (n : ℕ) : Prop :=
  let A := hG.traceField hx hs V (precision S r n)
  (packet A.le 1).ncard ≤ 2^n*(A.smallEmbeddings S (2^n)).ncard

theorem packetPasses_iff (S : Set (M.Loops x)) (n : ℕ) :
    hG.PacketPasses hx hs V S n ↔ Passes (V.integerPiMatrices x) (hG.galoisAction hx) S n := by
  simp only [PacketPasses,TraceField.ncard,TraceField.count_small,Passes]

theorem finiteTrace_iff_packetPasses {S : Set (M.Loops x)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    hG.FiniteTrace hx V ↔ ∃ᶠ n in atTop, hG.PacketPasses hx hs V S n := by
  simp only [packetPasses_iff]
  exact finite_iff_frequently_passes _ _ (hG.continuous_galoisAction_apply hx) hg hS (V.semisimple_integerPiMatrices hs x)

theorem hasAdjoint_iff_packetPasses {hs : M.Smooth} {V : Variation M r} (D : V.MonodromySplit hs x)
    {S : Set (M.Loops x)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    hG.HasAdjoint hx D ↔ ∃ᶠ n in atTop, hG.PacketPasses hx hs D.moving.variation S n :=
  (hG.hasAdjoint_iff hx D).trans (hG.finiteTrace_iff_packetPasses hx hs _ hS hg)

theorem eventually_uniform_packet_test {S : Set (M.Loops x)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤)
    (R : ℕ) : ∀ᶠ n in atTop, ∀ r ≤ R, ∀ V : Variation M r, hG.FiniteTrace hx V ↔ hG.PacketPasses hx hs V S n := by
  simp only [packetPasses_iff]
  exact eventually_uniform_trace_test hs x _ (hG.continuous_galoisAction_apply hx) hS hg R

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
