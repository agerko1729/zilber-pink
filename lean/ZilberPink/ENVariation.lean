import ZilberPink.ENHorizontal
import ZilberPink.ENPolarization
import ZilberPink.WeilTransport
import ZilberPink.AnalyticZeroSet

/-!
# The integral weight-zero variation of endomorphisms

In each marking the lattice is the full matrix lattice in the
original integral basis. Both integral transition matrices on an
overlap are used to act by conjugation.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {r : ℕ}

namespace EndHodge

theorem piece_transport {w : ℤ} {a : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ}
    {B C : Mat r} (hB : Polarized w a Q B) (hC : Polarized w a R C) (e : RationalChange r)
    (he : ∀ p, e.l.mulVec '' piece a B p = piece a C p) (p : ℤ) :
    (action e.l).mulVec '' piece (label a) (action B) p = piece (label a) (action C) p := by
  let T := action e.l
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  have hj (z : ℂ) (hz : z ≠ 0) :
      torusOperator 0 (label a) (action C) z * T = T * torusOperator 0 (label a) (action B) z := by
    rw [← action_torusOperator w a hC.basis hz, ← action_torusOperator w a hB.basis hz]
    unfold T
    rw [← action_mul, ← action_mul, intertwine_torusOperator hB hC hr (e.step_image hB.basis hC.basis he)]
  have hl : Function.LeftInverse (action e.v).mulVec T.mulVec := by
    intro u
    rw [Matrix.mulVec_mulVec, show T = action e.l from rfl, ← action_mul, e.vl, action_one, Matrix.one_mulVec]
  have hv : Function.RightInverse (action e.v).mulVec T.mulVec := by
    intro u
    rw [Matrix.mulVec_mulVec, show T = action e.l from rfl, ← action_mul, e.lv, action_one, Matrix.one_mulVec]
  change T.mulVec '' _ = _
  ext v
  obtain ⟨u,rfl⟩ := hv.surjective v
  rw [hl.injective.mem_set_image, weightZero_piece_iff (action_det_ne hB.basis),
    weightZero_piece_iff (action_det_ne hC.basis)]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [Matrix.mulVec_mulVec, hj z hz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hl.injective.eq_iff]

end EndHodge

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i j x : X}

theorem endomorphism_change (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    (EndHodge.pair (V.change i j x) (V.change j i x)).map (Int.castRingHom ℂ) =
      EndHodge.action (V.transition hi hj).l := by
  rw [EndHodge.pair_map, EndHodge.action, Matrix.inv_eq_right_inv (V.transition hi hj).lv]
  rfl

noncomputable def endomorphisms : Variation M (r*r) where
  weight := 0
  label := EndHodge.label V.label
  patch := V.patch
  covers := V.covers
  openPatch := V.openPatch
  change i j x := EndHodge.pair (V.change i j x) (V.change j i x)
  id_change i x hi := by rw [V.id_change i x hi, EndHodge.pair_one]
  cocycle i j k x hi hj hk := by
    rw [EndHodge.pair_mul, V.cocycle i j k x hi hj hk, V.cocycle k j i x hk hj hi]
  locallyConstant i j x hi hj := by
    obtain ⟨l, hl, U, hU, hu⟩ := V.locallyConstant i j x hi hj
    obtain ⟨S, hS, hs⟩ := (V.locallyConstant j i x hj hi).in_chart hl
    exact ⟨l, hl, U ∩ S, Filter.inter_mem hU hS, fun y hy h =>
      congrArg₂ EndHodge.pair (hu y hy h.1) (hs y hy h.2)⟩
  Q i := EndHodge.form (V.Q i)
  H i x := EndHodge.action (V.H i x)
  polarized i x hi := EndHodge.polarized (V.polarized i x hi)
  isometry i j x hi hj v u := by
    rw [V.endomorphism_change hi hj]
    exact EndHodge.pairing_transport (V.polarized _ _ hi).nondegenerate (V.polarized _ _ hj).nondegenerate
      (V.isometry i j x hi hj) v u
  compatibility i j x hi hj p := by
    rw [V.endomorphism_change hi hj]
    exact EndHodge.piece_transport (V.polarized _ _ hj) (V.polarized _ _ hi) (V.transition hi hj)
      (V.compatibility i j x hi hj) p
  transversality i d f hf hi := by
    obtain ⟨B, hb⟩ := V.transversality i d f hf hi
    exact ⟨fun t => EndHodge.action (B t), EndHodge.horizontalFrame hb (hi.mono fun _ h => (V.polarized i _ h).basis)⟩

@[simp] theorem endomorphisms_weight : V.endomorphisms.weight = 0 := rfl

theorem endomorphisms_torusOperator (hi : x ∈ V.patch i) {z : ℂ} (hz : z ≠ 0) :
    torusOperator V.endomorphisms.weight V.endomorphisms.label (V.endomorphisms.H i x) z =
      EndHodge.action (torusOperator V.weight V.label (V.H i x) z) :=
  (EndHodge.action_torusOperator _ _ (V.polarized _ _ hi).basis hz).symm

end Variation
end ZilberPink.Coordinates
