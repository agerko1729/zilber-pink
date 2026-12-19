import ZilberPink.FMMaximum
import ZilberPink.FMAlong
import ZilberPink.ConstantPeriodImage

/-!
# Finite monodromy on a compact smooth base

Descending through the Hodge labels, separate a moving
vector from one transported layer by a linear functional.
A maximum over all transports gives a vector which belongs
to every transported layer of that index. This contradicts
the separating property. Thus all transported filtrations
agree and the period rank is zero.
-/

namespace ZilberPink.Coordinates.Variation

open Set FiniteMonodromy

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {p : ℤ}

private theorem fixedLayer_of_absent (hn : p ∉ Finset.univ.image V.label) : V.FixedLayer z p := by
  rintro x γ v ⟨y, η, u, hu, he⟩
  have hz : u = 0 := funext fun j => hu j fun h => hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  rw [hz, Matrix.mulVec_zero] at he
  rw [← he]
  exact zero_in_columnSpace _ _

variable [IrreducibleSpace X] (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hΓ : (V.monodromyGroup z : Set (RationalChange r)).Finite)
include hs hk hΓ

private theorem fixedLayer_of_higher (hf : ∀ q, p < q → V.FixedLayer z q) : V.FixedLayer z p := by
  intro x γ u hu
  let B := (V.transportedFrame γ).val
  have hd : B.det ≠ 0 := (V.transportedFrame γ).property
  apply (mem_columns hd _ _).mpr
  intro j hj
  let L := ((LinearMap.proj j : Vec r →ₗ[ℂ] ℂ).comp B⁻¹.mulVecLin).toContinuousLinearMap
  change L u = 0
  by_contra hn
  obtain ⟨m, v, hm, hv, hn', heq, hb⟩ := V.exists_maximizing_vector hs hk hΓ L hu hn
  have h := V.maximizing_vector_mem hs hf hm hb heq hv γ
  exact hn' ((mem_columns hd _ _).mp h j hj)

/-- At each index the entire layer is the same after transport
along any path to the reference marking. -/
theorem fixedLayer_of_finite_monodromy (p : ℤ) : V.FixedLayer z p := by
  classical
  by_contra hn
  let K := (Finset.univ.image V.label).filter (fun q => ¬ V.FixedLayer z q)
  have hmem (q : ℤ) (hq : ¬ V.FixedLayer z q) : q ∈ K := by
    apply Finset.mem_filter.mpr
    exact ⟨Classical.byContradiction fun h => hq (V.fixedLayer_of_absent h), hq⟩
  obtain ⟨q, hq, hmax⟩ := K.exists_max_image id ⟨p, hmem p hn⟩
  apply (Finset.mem_filter.mp hq).2
  apply V.fixedLayer_of_higher hs hk hΓ
  intro t ht
  by_contra h
  exact ht.not_ge (hmax _ (hmem _ h))

theorem piece_transported_eq_of_finite_monodromy {x y : X}
    (γ : Path (M.point x) (M.point z)) (η : Path (M.point y) (M.point z)) (p : ℤ) :
    piece V.label (V.transportedFrame γ).val p = piece V.label (V.transportedFrame η).val p := by
  have hf := V.fixedLayer_of_finite_monodromy hs hk hΓ p
  exact Subset.antisymm (fun _ h => hf y η ⟨x, γ, h⟩) (fun _ h => hf x γ ⟨y, η, h⟩)

theorem period_eq_zero_of_finite_monodromy : V.data.p (whole X) = 0 := by
  letI := M.pathConnected_points
  apply V.period_eq_zero_of_chosenPeriodMap_constant (z := z) le_rfl
  intro x _ y _
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let η := PathConnectedSpace.somePath (M.point y) (M.point z)
  rw [V.chosenPeriodMap_eq_class le_rfl γ, V.chosenPeriodMap_eq_class le_rfl η, flagClass_eq_iff]
  have he (p : ℤ) : (1 : RationalChange r).l.mulVec '' piece V.label (V.transportedFrame γ).val p =
      piece V.label (V.transportedFrame η).val p := by
    rw [RationalChange.one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]
    exact V.piece_transported_eq_of_finite_monodromy hs hk hΓ γ η p
  refine ⟨1, (V.monodromyGroup z).one_mem, fun p => ?_⟩
  exact ((1 : RationalChange r).step_image (V.transportedFrame γ).property (V.transportedFrame η).property he p).symm

end ZilberPink.Coordinates.Variation
