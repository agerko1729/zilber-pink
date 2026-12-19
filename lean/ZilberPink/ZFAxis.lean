import ZilberPink.ZFBlock
import ZilberPink.ASSquare
import ZilberPink.FFAxes

/-!
# A full monodromy summand in a pair with a frozen factor

The independence statement is generic. It need
not hold at the point used to freeze the factor.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth} {z : X} {V : Variation M s}

theorem FullMonodromyLie.generic_le_at (h : V.FullMonodromyLie hs z) (x : X) :
    V.genericGroup x ⊆ V.algebraicMonodromy x := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  intro T ht
  have he := V.transport_maps_algebraicMonodromy γ.symm (h.generic_le (V.transport_maps_genericGroup γ ht))
  rw [V.transportChange_symm] at he
  exact (V.transportChange γ).reverse_act T ▸ he

variable (C : Variation M r) (hw : C.weight = V.weight)

omit [IrreducibleSpace X] in
theorem directSum_monodromy_block (x : X) (hc : ∀ γ : Path (M.point x) (M.point x), (C.transportChange γ).l = 1) :
    MapsTo (block (0 : Mat r)) (lie (V.algebraicMonodromy x)) (lie ((C.directSum V hw).algebraicMonodromy x)) := by
  let W := C.directSum V hw
  apply block_lie
  apply one_block_closure (W.rational_algebraicMonodromy x)
  rintro _ ⟨γ, rfl⟩
  have h := mem_matrixClosure (W.monodromyGroup x) (show W.transportChange γ ∈ W.monodromyGroup x from ⟨γ, rfl⟩)
  rwa [show (W.transportChange γ).l = _ from C.directSum_transport V hw γ, hc] at h

theorem directSum_generic_additive (h : V.FullMonodromyLie hs z)
    (hc : ∀ x (γ : Path (M.point x) (M.point x)), (C.transportChange γ).l = 1) :
    (C.directSum V hw).data.a (whole X) = C.data.a (whole X) + V.data.a (whole X) := by
  let W := C.directSum V hw
  obtain ⟨x, hx, hm⟩ := (W.domain_isGreatest (whole X)).1
  have hl := (C.directSum_quotient_left V hw).max_of_max hs hx hm
  have hr := (C.directSum_quotient_right V hw).max_of_max hs hx hm
  have he := V.genericGroup_eq_of_max hs (V.group_of_max_orbit_smooth hs hx hr)
  have he' := W.genericGroup_eq_of_max hs (W.group_of_max_orbit_smooth hs hx hm)
  have hv := lieSpace_mono (V.rational_genericGroup hs x) (V.rational_algebraicMonodromy x) (h.generic_le_at x)
  have hk : C.rightAxis V hw x = V.pointLieSpace x := by
    refine le_antisymm (C.rightAxis_le V hw x) fun T ht => (C.mem_rightAxis V hw x T).mpr ?_
    change block 0 T ∈ lie (W.markedGroup x x)
    rw [← he']
    apply W.lie_algebraicMonodromy_le hs x
    apply directSum_monodromy_block C hw x (hc x)
    apply hv
    change T ∈ lie (V.genericGroup x)
    rwa [he]
  have hf := C.directSum_point_increment V hw x
  rw [hk, hm, hl] at hf
  change _ = V.pointOrbitRank x at hf
  exact sub_eq_iff_eq_add'.mp (hf.trans hr)

end ZilberPink.Coordinates.Variation
