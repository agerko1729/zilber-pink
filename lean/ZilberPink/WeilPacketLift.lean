import ZilberPink.WeilPacketArithmetic
import ZilberPink.WeilPacketEnlargement

/-!
# Small readings on an enlarged arithmetic packet

The data field and the selected embeddings may vary with
the precision. The witnessing Galois lift of each embedding
is used only over the reduced trace field.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Filter GaloisPacket Trace.ShortWords

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {d r : ℕ} {M : ProjectiveModel X d}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    (hs : M.Smooth) (V : Variation M r) (S : Set (M.Loops x)) (n : ℕ)

theorem packetPasses_of_lifts
    (L : SubfieldQ) [FiniteDimensional ℚ L]
    (hL : (hG.traceField hx hs V (precision S r n)).K ≤ L) (U : Set (L →+* ℂ))
    (hu : (packet ((hG.traceField hx hs V (precision S r n)).le.trans hL) 1).ncard ≤ 2^n*U.ncard)
    (hv : ∀ σ ∈ U, ∃ g : hG.galoisGroup hx,
      σ.comp (IntermediateField.inclusion hL).toRingHom = embedding _ (hG.inclusion hx g) ∧
      ∀ a ∈ Energy.tests S (2*r^2), ∃ t : ℤ, |t| ≤ 2^n ∧
        translated (V.integerPiMatrices x) (hG.galoisAction hx) (precision S r n) g (Trace.eta _ a) =
          (t : ZMod (2^(precision S r n)))) : hG.PacketPasses hx hs V S n := by
  let A := hG.traceField hx hs V (precision S r n)
  apply frequency_of_restrictions A.le hL (A.smallEmbeddings S (2^n)) U _ _ hu
  intro σ hσ
  obtain ⟨g,he,ht⟩ := hv σ hσ
  let τ : packet A.le 1 := ⟨_,A.base_mem g⟩
  refine ⟨τ,?_,he⟩
  intro a ha
  obtain ⟨t,hb,hg⟩ := ht a ha
  exact ⟨t,by exact_mod_cast hb,by rw [A.reading_eq τ (g := g) rfl]; exact hg⟩

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
