import ZilberPink.MJCenter
import ZilberPink.MJPerfect

/-!
# The fixed Lie summand under a level change

For any monodromy splitting the fixed summand is exactly
the centralizer of the monodromy Lie algebra in the generic
Lie algebra. A group normalizing both preserves this space.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open EndHodge Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Subgroup (RationalChange r)}

theorem mem_fixed_iff (T : Mat r) :
    pack T ∈ D.F.space ↔ T ∈ lie (V.genericGroup z) ∧ T ∈ V.monodromyCentralizer z := by
  constructor
  · intro h
    exact ⟨(pack_mem_lieSubspace _).mp ((le_sup_right.trans D.full.le) h), fun _ ha => D.commute ha h⟩
  rintro ⟨ht,hc⟩
  obtain ⟨A,ha,B,hb,rfl⟩ := D.decompose ht
  have hA : A ∈ V.monodromyCentralizer z := by
    rw [← add_sub_cancel_right A B]
    exact (V.monodromyCentralizer z).sub_mem hc (fun _ hx => D.commute hx hb)
  have hz : A = 0 := by
    apply V.eq_zero_of_central_derived z hs (V.lie_algebraicMonodromy_le_derivedSpan hs z ha)
    intro T hT
    obtain ⟨E,he,hE⟩ := D.actions_eq T hT
    simpa only [sub_add_cancel] using (hE A ha).add_left (hA E he)
  rw [hz, zero_add]
  exact hb

theorem preserves_fixed (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hM : ∀ e ∈ Γ, MapsTo e.act (lie (V.algebraicMonodromy z)) (lie (V.algebraicMonodromy z))) :
    ∀ e ∈ Γ, MapsTo (action e.l).mulVec D.F.space D.F.space := by
  intro e he v hv
  let T := unpack v
  have hT : pack T ∈ D.F.space := by rwa [pack_unpack]
  obtain ⟨ht,hc⟩ := (D.mem_fixed_iff T).mp hT
  have h : (action e.l).mulVec v = pack (e.act T) := by
    rw [← pack_unpack ((action e.l).mulVec v), action, unpack_mulVec, Matrix.inv_eq_right_inv e.lv]
    rfl
  rw [h]
  apply (D.mem_fixed_iff _).mpr
  refine ⟨e.maps_lie (hN e he) ht, fun A ha => ?_⟩
  have h' := congrArg e.act (hc (e.reverse.act A) (hM e⁻¹ (Γ.inv_mem he) ha)).eq
  simpa only [RationalChange.act_mul, RationalChange.act_reverse] using h'

include D in
theorem preserves_monodromy_of_mem_generic {e : RationalChange r} (he : e.l ∈ V.genericGroup z) :
    MapsTo e.act (lie (V.algebraicMonodromy z)) (lie (V.algebraicMonodromy z)) := by
  have h := D.moving.based_genericGroup_le_normalizer D.monodromy he
  intro T hT
  have ht := h.2 T hT
  rwa [Matrix.inv_eq_right_inv e.lv] at ht

end ZilberPink.Coordinates.Variation.MonodromySplit
