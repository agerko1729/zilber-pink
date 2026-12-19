import ZilberPink.SPJointPowers
import ZilberPink.SPPowerFibers
import ZilberPink.CurveCriterion

/-!
# The fiber power argument for an actual family

For a closed family in the product of two smooth irreducible
models, finiteness of optima on the power of order one more
than the parameter dimension implies uniform finiteness on
all fibers. No arithmetic descent hypothesis is needed for
this implication.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set FiberPower

variable (D B : ModelObj) (A : D.X → Set B.X) {w : ℤ} (W : WeightedVariation B.M w)

private theorem push_base (b : D.X) :
    (D.packed B).push 0 (ZilberPink.point b) = {(b, [])} :=
  (D.packed B).push_point (i := 0) b

private theorem single_rank (b : D.X) (Y : Subvariety B.X) :
    (D.powerFamily B A W).a (box b [(Y : Set B.X)]) = W.V.data.a Y := by
  let E := D.M.productVariety B.M (ZilberPink.point b) Y
  let f := D.M.regular_snd B.M
  have he : f.imageClosure E = Y := by
    have ht : ProjectiveModel.Product.snd '' (E : Set (D.M.Product B.M)) = (Y : Set B.X) := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy.2, fun hx => ⟨⟨b, x⟩, ⟨rfl, hx⟩, rfl⟩⟩
    exact SetLike.coe_injective ((congrArg closure ht).trans Y.isClosed.closure_eq)
  have hb : box b [(Y : Set B.X)] = (D.packed B).push 1 E := by
    change FiberPower.step {(b, [])} _ = _
    rw [← D.push_base B b]
    exact (D.push_product B (i := 0) _ _).symm
  rw [hb, PackedModels.a_push, joint_one]
  exact (W.V.pullback_ranks f B.smooth E).2.trans (congrArg W.V.data.a he)

theorem power_laws (hA : D.ClosedFamily B A) : Laws (D.powerFamily B A W) where
  extensive := (D.packed B).extensive
  closed := by
    rintro i _ ⟨Z, _, rfl⟩
    exact (D.packed B).cl_push i Z
  forget_mem := by
    rintro i _ ⟨Z, hZ, rfl⟩
    let p := Projection.drop .all
    exact ⟨_, D.delete_inside B A hA p hZ, (D.power_project B A W _ p Z).symm⟩
  base_point b := ⟨ZilberPink.point b, by rw [input_zero]; exact subset_univ _, D.push_base B b⟩
  point_mem := by
    rintro i _ _ ⟨Z, hZ, rfl⟩ ⟨x, hx, rfl⟩
    exact ⟨ZilberPink.point x, singleton_subset_iff.mpr (hZ hx), (D.packed B).push_point x⟩
  nonempty := by
    rintro b _ ⟨Y, _, rfl⟩
    exact Y.isIrreducible.nonempty
  step_mem := by
    rintro i b _ _ ⟨Z, hZ, rfl⟩ hb ⟨Y, hY, rfl⟩
    exact ⟨_, D.product_inside B A hZ hb hY, D.push_product B Z Y⟩
  mono := by
    rintro i _ _ ⟨Z, _, rfl⟩ ⟨Y, _, rfl⟩ h
    rw [PackedModels.a_push, PackedModels.a_push]
    exact (D.joint B W i).V.domain_mono (((D.packed B).push i).le_iff_le.mp h)
  increment := by
    rintro p i _ _ ⟨Z, _, rfl⟩ ⟨Y, _, rfl⟩ h
    rw [power_project, power_project]
    rw [PackedModels.a_push, PackedModels.a_push, PackedModels.a_push, PackedModels.a_push]
    exact (D.joint_quotient B W i p).increment_imageClosure (D.power B i).smooth (D.power B _).smooth
      (((D.packed B).push i).le_iff_le.mp h)
  generic := by
    rintro i _ ⟨Z, _, rfl⟩
    obtain ⟨x, hx, he⟩ := ((D.joint B W i).V.domain_isGreatest Z).1
    refine ⟨(D.packed B).pack i x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← PackedModels.push_point, PackedModels.a_push, PackedModels.a_push, Variation.domain_point]
    exact he
  unit := by
    rintro _ ⟨Z, _, rfl⟩
    rw [PackedModels.a_push, joint_zero]
    change (maxRank 0 _ : ℤ) = 0
    simp [maxRank]
  single := by
    rintro b _ ⟨Y, _, rfl⟩
    exact (D.single_rank B A W b Y).trans (B.label_apply W.V.data.a Y).symm
  base_dim := by
    rintro _ ⟨Z, _, rfl⟩
    rw [PackedModels.dim_push]
    exact (sdim_strictMono D.smooth.1).monotone (le_whole Z)
  point_dim b := by
    rw [← D.push_base B b, PackedModels.dim_push]
    exact D.point_dim b
  step_dim := by
    rintro i b _ _ ⟨Z, _, rfl⟩ _ ⟨Y, _, rfl⟩
    change (D.powerFamily B A W).dim (FiberPower.step ((D.packed B).push i Z) (Y : Set B.X)) =
      (D.powerFamily B A W).dim ((D.packed B).push i Z) + (D.powerFamily B A W).dimB Y
    rw [← D.push_product B Z Y, PackedModels.dim_push, PackedModels.dim_push, PackedModels.dimB_coe]
    exact (D.power B i).M.sdim_productVariety B.M Z Y
  full_bound := by
    let M := D.power B ((D.powerFamily B A W).t + 1)
    refine ⟨sdim (whole M.X), ?_⟩
    rintro _ ⟨Z, _, rfl⟩
    rw [PackedModels.dim_push]
    exact (sdim_strictMono M.smooth.1).monotone (le_whole Z)
  full_inc := by
    rintro _ ⟨Z, _, rfl⟩ _ ⟨Y, _, rfl⟩ h
    rw [PackedModels.dim_push, PackedModels.dim_push]
    exact sdim_strictMono (D.power B _).smooth.1 (((D.packed B).push _).lt_iff_lt.mp h)
  fiber_bound b := by
    refine ⟨sdim (whole B.X), ?_⟩
    rintro _ ⟨Y, _, rfl⟩
    change B.label sdim (Y : Set B.X) ≤ _
    rw [B.label_apply]
    exact (sdim_strictMono B.smooth.1).monotone (le_whole Y)
  fiber_inc := by
    rintro b _ ⟨Z, _, rfl⟩ _ ⟨Y, _, rfl⟩ h
    change B.label sdim (Z : Set B.X) < B.label sdim (Y : Set B.X)
    rw [B.label_apply, B.label_apply]
    exact sdim_strictMono B.smooth.1 (B.sets.lt_iff_lt.mp h)
  fiber_dim := fun hY hZ => D.power_fiber_dim B A W (D.joint B W) hY hZ

theorem uniform_optima_of_power (hA : D.ClosedFamily B A)
    (h : let m := (Order.height (whole D.X)).toNat + 1
      (optima (D.joint B W m).V.data.e (inside ((D.packed B).input A m))).Finite) :
    ∃ N : ℕ, ∀ b, (optima W.V.data.e (inside (A b))).Finite ∧
      (optima W.V.data.e (inside (A b))).ncard ≤ N :=
  (D.packed B).uniform_of_power A W (D.joint B W) (D.power_laws B A W hA)
    (fun _ _ _ hY => D.bound_power_components B A W (D.joint B W) hY) h

end ZilberPink.Coordinates.ModelObj
