import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.LatticeCover

/-!
# Integral parallel transport

The covering map supplies a unique continuous lift from each lattice
vector. In a flat marking each lift is locally constant. This gives
additivity, so the covering monodromy acts by integral linear
equivalences in the chosen endpoint markings.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : M.Points}

/-- The lattice in the marking at `x` identifies with the fiber of the covering over `x`. -/
noncomputable def latticeFiber (x : M.Points) :
    (Fin r → ℤ) ≃ (V.latticeCore.proj ⁻¹' {x}) where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, v⟩, hy⟩
    change y = x at hy
    subst y
    rfl

/-- Continuous lift starting at the vector `v` in the marking at `x`. -/
noncomputable def latticeLift (γ : Path x y) (v : Fin r → ℤ) : C(I, V.latticeCore.TotalSpace) :=
  V.lattice_isCoveringMap.liftPath γ ⟨x, v⟩ γ.source

@[simp]
theorem latticeLift_proj (γ : Path x y) (v : Fin r → ℤ) (t : I) :
    (V.latticeLift γ v t).1 = γ t :=
  congrFun (V.lattice_isCoveringMap.liftPath_lifts γ ⟨x, v⟩ γ.source) t

/-- Read the lift in the marking chosen at the current point. -/
noncomputable def lifted (γ : Path x y) (v : Fin r → ℤ) (t : I) : Fin r → ℤ :=
  (V.latticeLift γ v t).2

@[simp]
theorem lifted_zero (γ : Path x y) (v : Fin r → ℤ) : V.lifted γ v 0 = v :=
  congrArg (fun p : V.latticeCore.TotalSpace => (show Fin r → ℤ from p.2))
    (V.lattice_isCoveringMap.liftPath_zero γ ⟨x, v⟩ γ.source)

theorem latticeLift_triv (γ : Path x y) (v : Fin r → ℤ) (i : X) (t : I) :
    (V.latticeCore.localTriv i (V.latticeLift γ v t)).2 =
      (V.change i (M.value (γ t)) (M.value (γ t))).mulVec (V.lifted γ v t) := by
  rw [← V.latticeLift_proj γ v t]
  rfl

/-- Locally along the path the lift has constant coordinates in any available marking. -/
theorem lifted_near_in (γ : Path x y) (v : Fin r → ℤ) (t : I) (i : X)
    (hi : M.value (γ t) ∈ V.patch i) :
    ∀ᶠ s in 𝓝 t, M.value (γ s) ∈ V.patch i ∧
      (V.change i (M.value (γ s)) (M.value (γ s))).mulVec (V.lifted γ v s) =
        (V.change i (M.value (γ t)) (M.value (γ t))).mulVec (V.lifted γ v t) := by
  have hm : ∀ᶠ s in 𝓝 t, M.value (γ s) ∈ V.patch i :=
    γ.continuous.continuousAt.eventually ((V.isOpen_latticePatch i).mem_nhds hi)
  let e := V.latticeCore.localTriv i
  have he : V.latticeLift γ v t ∈ e.source := by
    change M.value (V.latticeLift γ v t).1 ∈ V.patch i
    rwa [V.latticeLift_proj]
  have hc : ContinuousAt (fun s => (e (V.latticeLift γ v s)).2) t :=
    ((e.toOpenPartialHomeomorph.continuousAt he).comp (V.latticeLift γ v).continuous.continuousAt).snd
  have hs : ∀ᶠ s in 𝓝 t, (e (V.latticeLift γ v s)).2 = (e (V.latticeLift γ v t)).2 := by
    simpa only [ContinuousAt, nhds_discrete (Fin r → ℤ), tendsto_pure] using hc
  simpa only [e, latticeLift_triv] using hm.and hs

theorem lifted_near (γ : Path x y) (v : Fin r → ℤ) (t : I) :
    ∀ᶠ s in 𝓝 t,
      let a := M.value (γ t)
      let b := M.value (γ s)
      b ∈ V.patch a ∧ (V.change a b b).mulVec (V.lifted γ v s) = V.lifted γ v t := by
  simpa only [V.id_change _ _ (V.covers _), Matrix.one_mulVec] using
    V.lifted_near_in γ v t _ (V.covers (M.value (γ t)))

theorem lifted_add (γ : Path x y) (v w : Fin r → ℤ) (t : I) :
    V.lifted γ (v + w) t = V.lifted γ v t + V.lifted γ w t := by
  let P := fun s => V.lifted γ (v + w) s = V.lifted γ v s + V.lifted γ w s
  have hc : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    filter_upwards [V.lifted_near γ (v + w) u, V.lifted_near γ v u, V.lifted_near γ w u]
      with s hs hv hw
    let e := V.latticeChange (M.value (γ u)) (M.value (γ s)) (M.value (γ s)) hs.1 (V.covers _)
    apply propext
    change V.lifted γ (v + w) s = V.lifted γ v s + V.lifted γ w s ↔ _
    rw [← e.injective.eq_iff, map_add]
    simp only [e, latticeChange_apply, hs.2, hv.2, hw.2, P]
  change P t
  rw [hc.apply_eq_of_preconnectedSpace t 0]
  simp only [P, lifted_zero]

/-- Integral linear transport in the preferred markings at the two endpoints. -/
noncomputable def latticeTransport (γ : Path x y) : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
  let h := V.lattice_isCoveringMap
  let q := Path.Homotopic.Quotient.mk γ
  let e := Equiv.ofBijective (h.monodromy q) (h.monodromy_bijective q)
  (show (Fin r → ℤ) ≃+ (Fin r → ℤ) from
    { toEquiv := ((V.latticeFiber x).trans e).trans (V.latticeFiber y).symm
      map_add' := fun v w => V.lifted_add γ v w 1 }).toIntLinearEquiv

@[simp]
theorem lifted_one (γ : Path x y) (v : Fin r → ℤ) :
    V.lifted γ v 1 = V.latticeTransport γ v := rfl

theorem latticeTransport_monodromy (γ : Path x y) (v : Fin r → ℤ) :
    V.latticeFiber y (V.latticeTransport γ v) =
      V.lattice_isCoveringMap.monodromy (.mk γ) (V.latticeFiber x v) :=
  (V.latticeFiber y).apply_symm_apply _

@[simp]
theorem latticeTransport_refl (x : M.Points) :
    V.latticeTransport (.refl x) = LinearEquiv.refl ℤ (Fin r → ℤ) := by
  apply LinearEquiv.ext
  intro v
  apply (V.latticeFiber x).injective
  rw [latticeTransport_monodromy, Path.Homotopic.Quotient.mk_refl,
    V.lattice_isCoveringMap.monodromy_refl]
  rfl

@[simp]
theorem latticeTransport_trans (γ : Path x y) (η : Path y z) :
    V.latticeTransport (γ.trans η) = (V.latticeTransport γ).trans (V.latticeTransport η) := by
  apply LinearEquiv.ext
  intro v
  apply (V.latticeFiber z).injective
  rw [LinearEquiv.trans_apply, latticeTransport_monodromy, latticeTransport_monodromy,
    latticeTransport_monodromy, Path.Homotopic.Quotient.mk_trans,
    V.lattice_isCoveringMap.monodromy_trans_apply]

theorem latticeTransport_homotopic {γ η : Path x y} (h : γ.Homotopic η) :
    V.latticeTransport γ = V.latticeTransport η := by
  have he : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk η := Quotient.sound h
  apply LinearEquiv.ext
  intro v
  apply (V.latticeFiber y).injective
  rw [latticeTransport_monodromy, latticeTransport_monodromy, he]

@[simp]
theorem latticeTransport_symm (γ : Path x y) :
    V.latticeTransport γ.symm = (V.latticeTransport γ).symm := by
  have he := V.latticeTransport_homotopic (Path.Homotopic.symm_trans γ)
  rw [latticeTransport_trans, latticeTransport_refl] at he
  apply LinearEquiv.ext
  intro v
  apply (V.latticeTransport γ).eq_symm_apply.mpr
  exact DFunLike.congr_fun he v

end ZilberPink.Coordinates.Variation
