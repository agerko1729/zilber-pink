import ZilberPink.GaugeCorrectionPaths
import ZilberPink.ScottIrreducible

/-!
# Propagation of a locally flat complex subspace

On an irreducible local system a subspace compatible
with the local identifications is everywhere zero or
everywhere the full fiber.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix Filter unitInterval
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {U : X → Submodule ℂ (Vec r)}

def FlatSpace (U : X → Submodule ℂ (Vec r)) : Prop :=
  ∀ x, M.Near x (fun y => ∀ hy : y ∈ V.patch x, ∀ v,
    (V.transition (V.covers y) hy).l.mulVec v ∈ U y ↔ v ∈ U x)

variable {V}

theorem FlatSpace.transport (h : V.FlatSpace U) {x y : X} (γ : Path (M.point x) (M.point y)) (v : Vec r) :
    (V.transportChange γ).l.mulVec v ∈ U y ↔ v ∈ U x := by
  let a := fun t : I => M.value (γ t)
  let p := fun t : I => (V.transportAlong γ t).l.mulVec v ∈ U (a t)
  have hc : IsLocallyConstant p := by
    refine (IsLocallyConstant.iff_eventually_eq p).mpr fun t => ?_
    let Q := fun y : X => ∀ hy : y ∈ V.patch (a t), ∀ w,
      (V.transition (V.covers y) hy).l.mulVec w ∈ U y ↔ w ∈ U (a t)
    have ha : ∀ᶠ u in 𝓝 t, Q (a u) := γ.continuous.continuousAt.eventually
      ((M.eventually_point_iff (a t) (fun w => Q (M.value w))).mpr (h _))
    filter_upwards [V.transportAlong_near γ t,ha] with u hv he
    obtain ⟨hv,hh⟩ := hv
    let T := V.transition (V.covers (a u)) hv
    have hk : T.v * (V.transportAlong γ u).l = (V.transportAlong γ t).l :=
      congrArg RationalChange.l hh
    have hl : (V.transportAlong γ u).l = T.l * (V.transportAlong γ t).l := by
      rw [← hk,← mul_assoc,T.lv,one_mul]
    unfold p
    rw [hl,← mulVec_mulVec]
    exact propext (he hv _)
  have h₀ : (RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ))).l = 1 := by
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have he := hc.apply_eq_of_preconnectedSpace 1 0
  simpa only [p,a,Path.source,Path.target,ProjectiveModel.value_point,transportAlong_zero,
    transportAlong_one,h₀,one_mulVec,eq_iff_iff] using he

theorem FlatSpace.all_or_none [IrreducibleSpace X] (h : V.FlatSpace U) (x : X)
    (hi : Scott.Irreducible (V.piMatrices (M.point x))) : (∀ y, U y = ⊥) ∨ (∀ y, U y = ⊤) := by
  letI := M.pathConnected_points
  have hk : U x = ⊥ ∨ U x = ⊤ := by
    apply hi
    intro e
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective e.toPath
    change FundamentalGroup.fromPath (.mk γ) = e at hγ
    subst e
    exact fun v hv => (h.transport γ v).mpr hv
  let γ := fun y => PathConnectedSpace.somePath (M.point y) (M.point x)
  rcases hk with hb|ht
  · left
    intro y
    refine bot_unique fun v hv => ?_
    have hg := (h.transport (γ y) v).mpr hv
    rw [hb] at hg
    have he := congrArg (V.transportChange (γ y)).v.mulVec (show _ = 0 from hg)
    rwa [mulVec_mulVec,(V.transportChange (γ y)).vl,one_mulVec,mulVec_zero] at he
  right
  intro y
  exact top_unique fun v _ => (h.transport (γ y) v).mp (ht.symm ▸ Submodule.mem_top)

end
end ZilberPink.Coordinates.Variation
