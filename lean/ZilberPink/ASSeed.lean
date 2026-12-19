import ZilberPink.ASSquare

/-!
# Identity in the loop span

The integral coordinates come from a retraction of the
saturated lattice. Moving just the second argument gives
a cyclic vector at the base point of the square.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set HodgeSum EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

noncomputable def encode : Mat r →ₗ[ℂ] Vec D.s :=
  D.E.L.mulVecLin.comp ((unpackEquiv (r + r)).symm.toLinearMap.comp (homMap r))

theorem decode_encode {T : Mat r} (h : T ∈ V.loopSpan z) :
    D.E.A.mulVec (D.encode T) = pack (homBlock T) := by
  apply D.E.project
  change pack (homBlock T) ∈ D.E.space
  rw [D.space, mem_subspace, unpack_pack]
  exact V.homBlock_mem z h

theorem encode_surj (v : Vec D.s) : ∃ T ∈ V.loopSpan z, D.encode T = v := by
  have h := D.E.mem_space v
  rw [D.space, mem_subspace] at h
  obtain ⟨T, ht, he⟩ := h
  refine ⟨T, ht, D.E.injective ?_⟩
  rw [D.decode_encode ht, ← pack_unpack (D.E.A.mulVec v), ← he]
  rfl

theorem encode_inj : InjOn D.encode (V.loopSpan z) := by
  intro A ha B hb he
  apply homMap_injective
  change homBlock A = homBlock B
  rw [← unpack_pack (homBlock A), ← unpack_pack (homBlock B), ← D.decode_encode ha, ← D.decode_encode hb, he]

noncomputable def seed : Vec D.s := D.encode 1

theorem seed_integral : ∃ a : Fin D.s → ℤ, (fun j => (a j : ℂ)) = D.seed := by
  let T := homBlock (1 : Matrix (Fin r) (Fin r) ℤ)
  let f := Int.castRingHom ℂ
  have h : T.map f = homBlock (1 : Mat r) := by
    rw [homBlock_map, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨D.E.retract.mulVec (pack T), funext fun i => ?_⟩
  change f (D.E.retract.mulVec (pack T) i) = D.E.L.mulVec (pack (homBlock 1)) i
  rw [f.map_mulVec, ← h]
  rfl

theorem transport_encode {A B T : Mat r} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ht : T ∈ V.loopSpan z) (hbt : B * T * A⁻¹ ∈ V.loopSpan z)
    (γ : Path ((M.segre M).point ⟨z, z⟩) ((M.segre M).point ⟨z, z⟩))
    (hγ : (V.squarePair.transportChange γ).l = block A B) :
    (D.sub.variation.transportChange γ).l.mulVec (D.encode T) = D.encode (B * T * A⁻¹) := by
  apply D.E.injective
  rw [Matrix.mulVec_mulVec, D.sub.intertwine_transport γ, end_transport, based_loop, hγ,
    ← Matrix.mulVec_mulVec, D.decode_encode ht, D.decode_encode hbt]
  apply (unpackEquiv (r + r)).injective
  change unpack ((action (block A B)).mulVec (pack (homBlock T))) = unpack (pack (homBlock (B * T * A⁻¹)))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack, block_inv ha hb, block_mul_homBlock, homBlock_mul_block]

theorem transport_right (γ : Path (M.point z) (M.point z)) {T : Mat r} (ht : T ∈ V.loopSpan z) :
    (D.sub.variation.transportChange ((M.regular_mk_left M z).onPath γ)).l.mulVec (D.encode T) =
      D.encode ((V.transportChange γ).l * T) := by
  have h : (V.transportChange γ).l * T * (1 : Mat r)⁻¹ ∈ V.loopSpan z := by
    rw [inv_one, mul_one]
    exact V.loopSpan_mul z (V.loop_mem_span z γ) ht
  simpa only [inv_one, mul_one] using D.transport_encode (by simp) (V.transportChange γ).det_left_ne_zero
    ht h _ (V.squarePair_right z γ)

theorem transport_seed (γ : Path (M.point z) (M.point z)) :
    (D.sub.variation.transportChange ((M.regular_mk_left M z).onPath γ)).l.mulVec D.seed =
      D.encode (V.transportChange γ).l := by
  rw [seed, D.transport_right γ (V.loopSpan_one z), mul_one]

theorem seed_cyclic :
    let y := (M.segre M).point ⟨z, z⟩
    Submodule.span ℂ (range fun γ : Path y y => (D.sub.variation.transportChange γ).l.mulVec D.seed) = ⊤ := by
  let y := (M.segre M).point ⟨z, z⟩
  let S := Submodule.span ℂ (range fun γ : Path y y => (D.sub.variation.transportChange γ).l.mulVec D.seed)
  have h : V.loopSpan z ≤ S.comap D.encode := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(M.regular_mk_left M z).onPath γ, D.transport_seed γ⟩
  apply top_unique
  intro v _
  obtain ⟨T, ht, rfl⟩ := D.encode_surj v
  exact h ht

end ZilberPink.Coordinates.Variation.SquareSpan
