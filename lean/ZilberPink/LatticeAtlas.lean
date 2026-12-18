import ZilberPink.ComplexPoints
import ZilberPink.LatticeChanges

/-!
# From a locally trivial lattice to an atlas of integral markings

The total space carries a topology and the local trivializations
are fiberwise linear homeomorphisms over classical opens. The
projection, overlap matrices and their local constancy are not
additional hypotheses. Hodge data in these markings suffice to
construct a coordinate variation.
-/

namespace ZilberPink.Coordinates

open Bundle
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (r : ℕ)
    (E : M.Points → Type*) [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace (Fin r → ℤ) E)]

/-- A linear bundle trivialization chosen around each base point.
In particular, each fiber is free over the integers of rank `r`. -/
structure LatticeAtlas where
  chart : X → Trivialization (Fin r → ℤ) (π (Fin r → ℤ) E)
  linear : ∀ i, (chart i).IsLinear ℤ
  covers : ∀ i, M.point i ∈ (chart i).baseSet

namespace LatticeAtlas

/-- Choose a chart at each point from local triviality alone. -/
theorem nonempty_of_local
    (h : ∀ u : M.Points, ∃ e : Trivialization (Fin r → ℤ) (π (Fin r → ℤ) E),
      e.IsLinear ℤ ∧ u ∈ e.baseSet) : Nonempty (LatticeAtlas M r E) := by
  choose e he hu using h
  exact ⟨⟨e ∘ M.point, fun i => he (M.point i), fun i => hu (M.point i)⟩⟩

/-- Use the chosen trivializations of a mathlib fiber bundle. -/
noncomputable def ofFiberBundle [∀ u, TopologicalSpace (E u)] [FiberBundle (Fin r → ℤ) E]
    (h : ∀ u, (trivializationAt (Fin r → ℤ) E u).IsLinear ℤ) : LatticeAtlas M r E where
  chart i := trivializationAt (Fin r → ℤ) E (M.point i)
  linear i := h (M.point i)
  covers i := mem_baseSet_trivializationAt (Fin r → ℤ) E (M.point i)

variable {M r E} (L : LatticeAtlas M r E)

attribute [local instance] linear

/-- The classical open underlying the chart on the original point set. -/
def patch (i : X) : Set X := M.point ⁻¹' (L.chart i).baseSet

theorem openPatch (i x : X) (hx : x ∈ L.patch i) :
    M.Near x (fun y => y ∈ L.patch i) :=
  (M.isOpen_points_iff _).mp (L.chart i).open_baseSet x hx

/-- Integral coordinates of a fiber element in the chosen chart. -/
noncomputable def coordinates (i x : X) (hi : x ∈ L.patch i) :
    E (M.point x) ≃ₗ[ℤ] (Fin r → ℤ) :=
  (L.chart i).linearEquivAt ℤ (M.point x) hi

/-- Integral changes in the convention of the Hodge atlas. -/
noncomputable def change (i j x : X) : Matrix (Fin r) (Fin r) ℤ :=
  LatticeChanges.change (L.chart i) (L.chart j) (M.point x)

theorem change_coordinates (i j x : X) (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) (v : E (M.point x)) :
    (L.change i j x).mulVec (L.coordinates j x hj v) = L.coordinates i x hi v :=
  LatticeChanges.change_coordinates (L.chart i) (L.chart j) hi hj v

theorem id_change (i x : X) (hi : x ∈ L.patch i) : L.change i i x = 1 :=
  LatticeChanges.id_change (L.chart i) hi

theorem cocycle (i j k x : X) (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) (hk : x ∈ L.patch k) :
    L.change i j x * L.change j k x = L.change i k x :=
  LatticeChanges.cocycle (L.chart i) (L.chart j) (L.chart k) hi hj hk

theorem locallyConstant (i j x : X) (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    M.Near x (fun y => L.change i j y = L.change i j x) :=
  (M.eventually_point_iff x (fun u => L.change i j (M.value u) = L.change i j x)).mp
    (LatticeChanges.locallyConstant (L.chart i) (L.chart j) hi hj)

/-- Pointwise Hodge data in the integral trivializations. The
polarization is constant in each chosen marking. -/
structure PointData where
  weight : ℤ
  label : Fin r → ℤ
  Q : X → Matrix (Fin r) (Fin r) ℚ
  H : X → X → Mat r
  polarized : ∀ i x, x ∈ L.patch i → Polarized weight label (Q i) (H i x)
  isometry : ∀ i j x, x ∈ L.patch i → x ∈ L.patch j → ∀ v u,
    let T := (L.change i j x).map (Int.castRingHom ℂ)
    pairing (Q i) (T.mulVec v) (T.mulVec u) = pairing (Q j) v u
  compatibility : ∀ i j x, x ∈ L.patch i → x ∈ L.patch j → ∀ p,
    ((L.change i j x).map (Int.castRingHom ℂ)).mulVec '' piece label (H j x) p =
      piece label (H i x) p

/-- Pointwise Hodge data with horizontal filtration frames on plots. -/
structure HodgeData extends L.PointData where
  transversality : ∀ (i : X) (d : ℕ) (f : Vec d → X), M.Plot f →
    (∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ L.patch i) → ∃ B, HorizontalFrame label (H i ∘ f) B

/-- Assemble a variation using the derived transition laws. -/
noncomputable def variation (D : L.HodgeData) : Variation M r where
  weight := D.weight
  label := D.label
  patch := L.patch
  covers := L.covers
  openPatch := L.openPatch
  change := L.change
  id_change := L.id_change
  cocycle := L.cocycle
  locallyConstant := L.locallyConstant
  Q := D.Q
  H := D.H
  polarized := D.polarized
  isometry := D.isometry
  compatibility := D.compatibility
  transversality := D.transversality

end LatticeAtlas
end ZilberPink.Coordinates
