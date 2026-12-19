import ZilberPink.AVSTransport
import ZilberPink.ASCommute

/-!
# All geometric matrices on the square

Every loop in the square gives the matrix of a pair
of loops. Conversely paths in the two coordinate axes
realize every pair. Integral identities descend to
each coefficient field.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

theorem sandwichMatrix_loop (a b : V.monodromyGroup z) :
    ∃ γ : Path ((M.segre M).point ⟨z,z⟩) ((M.segre M).point ⟨z,z⟩),
      B.sandwichMatrix ℂ a.val.l b.val.l = (B.sub.variation.transportChange γ).l := by
  obtain ⟨α,ha⟩ := a.property
  obtain ⟨β,hb⟩ := b.property
  let x := (M.regular_mk_right M z).onPath α.symm
  let y := (M.regular_mk_left M z).onPath β
  refine ⟨x.trans y, ?_⟩
  rw [← ha, ← hb, transportChange_trans]
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  obtain ⟨T, ht, rfl⟩ := B.encode_surj u
  change _ = ((B.sub.variation.transportChange y).l * (B.sub.variation.transportChange x).l).mulVec (B.encode T)
  have hu := V.loopSpan_mul z ht (V.loop_mem_span z α)
  rw [← Matrix.mulVec_mulVec, B.transport_left α ht, B.transport_right β hu,
    sandwichMatrix_mulVec, ← encodeField_complex B T, decodeField_complex B ht, mul_assoc]
  rfl

variable (K : Type*) [Field K] (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (S : B.sub.variation.monodromyGroup ⟨z,z⟩ → Square ℤ B.s)
    (hS : ∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l)

include hR hS

theorem range_sandwichMatrix :
    (fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) ''
      (range (fun j => (R j).map (Int.castRingHom K)) ×ˢ range (fun j => (R j).map (Int.castRingHom K))) =
      range (fun j => (S j).map (Int.castRingHom K)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨L,P⟩, ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩, rfl⟩
    obtain ⟨γ,hγ⟩ := B.sandwichMatrix_loop i j
    let k : B.sub.variation.monodromyGroup ⟨z,z⟩ := ⟨_,γ,rfl⟩
    have he : (B.sandwichInt (R i) (R j)).map (Int.castRingHom ℂ) = (S k).map (Int.castRingHom ℂ) := by
      rw [← sandwichMatrix_cast, hR, hR, hS]
      exact hγ
    have ht : B.sandwichInt (R i) (R j) = S k :=
      Matrix.ext fun a b => Int.cast_injective (congrFun (congrFun he a) b)
    refine ⟨k, ?_⟩
    dsimp only
    rw [sandwichMatrix_cast, ht]
  rintro _ ⟨k,rfl⟩
  obtain ⟨γ,hγ⟩ := k.property
  let α := (M.regular_fst M).onPath γ
  let β := (M.regular_snd M).onPath γ
  let i : V.monodromyGroup z := ⟨_,α.symm,rfl⟩
  let j : V.monodromyGroup z := ⟨_,β,rfl⟩
  refine ⟨(_, _), ⟨mem_range_self i, mem_range_self j⟩, ?_⟩
  exact B.sandwichMatrix_transport K γ ((hR i).trans (V.transportChange_symm_l α)) (hR j)
    ((hS k).trans (congrArg RationalChange.l hγ.symm))

end ZilberPink.Coordinates.Variation.SquareSpan
