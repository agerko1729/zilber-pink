import ZilberPink.LatticeAtlas
import ZilberPink.LatticeCover

/-!
# Recovering the lattice covering from its matrices

The bundle built from the coordinate variation is homeomorphic
over the base to the given total space. The homeomorphism is
fiberwise linear and agrees in every chosen trivialization.
-/

namespace ZilberPink.Coordinates.LatticeAtlas

open Bundle Filter
open scoped Topology

private theorem continuousAt_of_charts {B F Z Z' : Type*}
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z] [TopologicalSpace Z']
    {p : Z → B} {p' : Z' → B} {f : Z → Z'} (e : Trivialization F p) (e' : Trivialization F p')
    (hp : p' ∘ f = p) (hU : e.baseSet = e'.baseSet)
    (he : ∀ z, p z ∈ e.baseSet → e' (f z) = e z) {z : Z} (hz : p z ∈ e.baseSet) :
    ContinuousAt f z := by
  have hs := e.mem_source.mpr hz
  apply e'.continuousAt_of_comp_left
  · rw [hp]
    exact e.continuousAt_proj hs
  · rw [← hU, show p' (f z) = _ from congrFun hp z]
    exact hz
  · have hh : e' ∘ f =ᶠ[𝓝 z] e := by
      filter_upwards [e.open_source.mem_nhds hs] with t ht
      exact he t (e.mem_source.mp ht)
    exact (e.toOpenPartialHomeomorph.continuousAt hs).congr_of_eventuallyEq hh

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {E : M.Points → Type*} [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace (Fin r → ℤ) E)] (L : LatticeAtlas M r E) (D : L.HodgeData)

include L in
/-- The projection of the given total space is already a
covering map, without further data on the fibers. -/
theorem isCoveringMap : IsCoveringMap (π (Fin r → ℤ) E) :=
  IsCoveringMap.mk _ (fun _ => Fin r → ℤ) (fun u => L.chart (M.value u)) (fun u => L.covers (M.value u))

/-- Coordinates in the marking chosen at the point itself. -/
noncomputable def selfCoordinates (u : M.Points) : E u ≃ₗ[ℤ] (Fin r → ℤ) :=
  L.coordinates (M.value u) (M.value u) (L.covers (M.value u))

private noncomputable def totalEquiv :
    TotalSpace (Fin r → ℤ) E ≃ (L.variation D).latticeCore.TotalSpace where
  toFun z := ⟨z.1, L.selfCoordinates z.1 z.2⟩
  invFun z := ⟨z.1, (L.selfCoordinates z.1).symm z.2⟩
  left_inv z := congrArg (TotalSpace.mk z.1) ((L.selfCoordinates z.1).symm_apply_apply z.2)
  right_inv z := congrArg (TotalSpace.mk z.1) ((L.selfCoordinates z.1).apply_symm_apply z.2)

private theorem totalEquiv_chart (i : X) (z : TotalSpace (Fin r → ℤ) E)
    (h : z.1 ∈ (L.chart i).baseSet) :
    (L.variation D).latticeCore.localTriv i (L.totalEquiv D z) = L.chart i z := by
  apply Prod.ext
  · exact ((L.chart i).coe_fst' h).symm
  · exact L.change_coordinates i (M.value z.1) (M.value z.1) h (L.covers _) z.2

/-- Gluing the derived matrices recovers the original total space
with its given topology. -/
noncomputable def totalHomeomorph :
    TotalSpace (Fin r → ℤ) E ≃ₜ (L.variation D).latticeCore.TotalSpace where
  toEquiv := L.totalEquiv D
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let i := M.value z.1
    exact continuousAt_of_charts (L.chart i) ((L.variation D).latticeCore.localTriv i)
      rfl rfl (L.totalEquiv_chart D i) (L.covers i)
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let i := M.value z.1
    refine continuousAt_of_charts ((L.variation D).latticeCore.localTriv i) (L.chart i)
      rfl rfl ?_ (L.covers i)
    intro t ht
    have he := L.totalEquiv_chart D i ((L.totalEquiv D).symm t) ht
    rw [Equiv.apply_symm_apply] at he
    exact he.symm

@[simp] theorem totalHomeomorph_proj (z : TotalSpace (Fin r → ℤ) E) :
    (L.variation D).latticeCore.proj (L.totalHomeomorph D z) = z.1 := rfl

theorem totalHomeomorph_mk (u : M.Points) (v : E u) :
    L.totalHomeomorph D ⟨u, v⟩ = ⟨u, L.selfCoordinates u v⟩ := rfl

theorem totalHomeomorph_chart (i : X) (z : TotalSpace (Fin r → ℤ) E)
    (h : z.1 ∈ (L.chart i).baseSet) :
    (L.variation D).latticeCore.localTriv i (L.totalHomeomorph D z) = L.chart i z :=
  L.totalEquiv_chart D i z h

end ZilberPink.Coordinates.LatticeAtlas

namespace ZilberPink.Coordinates

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

instance latticeCoreGroup (u : M.Points) : AddCommGroup (V.latticeCore.Fiber u) :=
  inferInstanceAs (AddCommGroup (Fin r → ℤ))

/-- In the reverse direction, take the markings of the lattice
covering obtained from the given variation. -/
noncomputable def latticeAtlas : LatticeAtlas M r V.latticeCore.Fiber where
  chart := V.latticeCore.localTriv
  linear i := ⟨fun u _ => (V.change i (M.value u) (M.value u)).mulVecLin.isLinear⟩
  covers := V.covers

@[simp] theorem latticeAtlas_patch (i : X) : V.latticeAtlas.patch i = V.patch i := rfl

/-- Recovery of the matrices is asserted on overlaps, where
the original change of marking is specified. -/
theorem latticeAtlas_change (i j x : X) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    V.latticeAtlas.change i j x = V.change i j x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨b, rfl⟩ := (V.latticeAtlas.coordinates j x hj).surjective v
  rw [V.latticeAtlas.change_coordinates i j x hi hj]
  exact V.latticeCore_transition i j ⟨M.point x, b⟩ hi hj

/-- The same Hodge data in the recovered lattice markings. -/
noncomputable def latticeHodgeData : V.latticeAtlas.HodgeData where
  weight := V.weight
  label := V.label
  Q := V.Q
  H := V.H
  polarized := V.polarized
  isometry i j x hi hj := by
    rw [V.latticeAtlas_change i j x hi hj]
    exact V.isometry i j x hi hj
  compatibility i j x hi hj := by
    rw [V.latticeAtlas_change i j x hi hj]
    exact V.compatibility i j x hi hj
  transversality := V.transversality

/-- The numerical group, domain and period tests are unchanged. -/
theorem latticeAtlas_data [IrreducibleSpace X] :
    (V.latticeAtlas.variation V.latticeHodgeData).data = V.data := rfl

end Variation

/-- An equivalent coordinate target using a lattice total space.
This retains the Hodge and plot conditions and the numerical locus
test of the original coordinate formulation. -/
theorem strongFiniteness_iff_lattice : StrongFiniteness ↔
    ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ) (M : ProjectiveModel X n),
      M.Smooth → ∀ (r : ℕ) (E : M.Points → Type) [∀ x, AddCommGroup (E x)]
      [TopologicalSpace (Bundle.TotalSpace (Fin r → ℤ) E)] (L : LatticeAtlas M r E)
      (D : L.HodgeData) (A : Set X), IsClosed A → LocusConclusion (L.variation D).data A := by
  constructor
  · intro h X _ _ n M hm r E _ _ L D A hA
    exact h X n M hm r (L.variation D) A hA
  · intro h X _ _ n M hm r V A hA
    rw [← V.latticeAtlas_data]
    exact h X n M hm r _ V.latticeAtlas V.latticeHodgeData A hA

end ZilberPink.Coordinates
