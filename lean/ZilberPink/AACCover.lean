import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Fundamental groups of finite coverings

The image is the stabilizer of one sheet. The cover
need not be connected.
-/

namespace ZilberPink.PathCover

open Set Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : Y → X}
    (h : IsCoveringMap π) (y : Y)

@[implicit_reducible] noncomputable def fiberAction : MulAction (FundamentalGroup X (π y)) ↥(π ⁻¹' {π y}) where
  smul a := h.monodromy a.toPath
  one_smul x := congrFun h.monodromy_refl x
  mul_smul a b x := h.monodromy_trans_apply b.toPath a.toPath x

theorem range_stabilizer :
    letI := fiberAction h y
    (FundamentalGroup.map ⟨π,h.continuous⟩ y).range =
      MulAction.stabilizer (FundamentalGroup X (π y)) (⟨y,rfl⟩ : π ⁻¹' {π y}) := by
  letI := fiberAction h y
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact h.monodromy_map b.toPath
  intro ha
  obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (mk γ) = a at hγ
  subst a
  let F := h.liftPath γ.toContinuousMap y γ.source
  have hF : F 1 = y := congrArg Subtype.val ha
  let δ : Path y y := ⟨F, h.liftPath_zero .., hF⟩
  have he : δ.map h.continuous = γ := by
    ext t
    exact congrFun (h.liftPath_lifts γ.toContinuousMap y γ.source) t
  exact ⟨.fromPath (mk δ), congrArg mk he⟩

theorem finite_index_of_finite_fiber (hf : (π ⁻¹' {π y}).Finite) :
    (FundamentalGroup.map ⟨π,h.continuous⟩ y).range.FiniteIndex := by
  letI : Finite ↥(π ⁻¹' {π y}) := hf.to_subtype
  letI := fiberAction h y
  rw [range_stabilizer h y]
  change (MulAction.stabilizer (FundamentalGroup X (π y)) (⟨y,rfl⟩ : π ⁻¹' {π y})).FiniteIndex
  rw [Subgroup.finiteIndex_iff, MulAction.index_stabilizer]
  exact ((ncard_pos (toFinite _)).mpr ⟨_, MulAction.mem_orbit_self _⟩).ne'

include h in
theorem fg_of_finite_cover (hf : (π ⁻¹' {π y}).Finite) [Group.FG (FundamentalGroup X (π y))] :
    Group.FG (FundamentalGroup Y y) := by
  let f := FundamentalGroup.map ⟨π,h.continuous⟩ y
  haveI : f.range.FiniteIndex := finite_index_of_finite_fiber h y hf
  have hi : Function.Injective f := h.injective_path_homotopic_map y y
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

end ZilberPink.PathCover
