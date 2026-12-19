import ZilberPink.MOSplit

/-!
# The moving sublattice in each original marking

After undoing the reference transport, its complex span
is exactly the monodromy Lie algebra based at the center
of the corresponding patch.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : X}

theorem transport_monodromySpace (γ : Path (M.point x) (M.point y)) :
    MapsTo (action (V.transportChange γ).l).mulVec (V.monodromySpace x) (V.monodromySpace y) := by
  intro u hu
  change unpack ((pair (V.transportChange γ).l (V.transportChange γ).l⁻¹).mulVec u) ∈ lie (V.algebraicMonodromy y)
  rw [unpack_mulVec, Matrix.inv_eq_right_inv (V.transportChange γ).lv]
  exact (V.transportChange γ).maps_lie (V.transport_maps_algebraicMonodromy γ) hu

namespace MonodromySplit

variable {V} [IrreducibleSpace X] {hs : M.Smooth} (D : V.MonodromySplit hs z)

theorem original_monodromySpace {i : X} (F : IntegralEmbedding (r * r) D.s)
    (h : F.A = action (V.referenceTransport z i).v * D.E.A) : F.space = V.monodromySpace i := by
  obtain ⟨γ, he⟩ := V.exists_referenceTransport z i
  rw [← he] at h
  have hp := V.transport_monodromySpace γ.symm
  rw [V.transportChange_symm, RationalChange.inv_l] at hp
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, h, ← Matrix.mulVec_mulVec]
    exact hp (D.monodromy.le (D.E.mem_space v))
  intro v hv
  obtain ⟨u, hu⟩ := D.monodromy.ge (V.transport_monodromySpace γ hv)
  change D.E.A.mulVec u = _ at hu
  refine ⟨u, ?_⟩
  rw [Matrix.mulVecLin_apply, h, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec,
    ← action_mul, RationalChange.vl, action_one, Matrix.one_mulVec]

theorem exists_original_monodromy :
    ∃ F : X → IntegralEmbedding (r * r) D.s,
      (∀ i, (F i).space = V.monodromySpace i) ∧
      (∀ i x, x ∈ D.moving.variation.patch i →
        (F i).Compatible V.endomorphisms.label (V.endomorphisms.H i x) D.moving.label (D.moving.H i x)) ∧
      ∀ i j x, x ∈ D.moving.variation.patch i → x ∈ D.moving.variation.patch j →
        (F i).entry * D.moving.variation.change i j x = V.endomorphisms.change i j x * (F j).entry := by
  obtain ⟨F, he, hc, ht⟩ := V.endSubsystem_original hs z D.moving
  exact ⟨F, fun i => D.original_monodromySpace (F i) (he i), hc, ht⟩

end MonodromySplit
end ZilberPink.Coordinates.Variation
