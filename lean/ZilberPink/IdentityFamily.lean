import ZilberPink.BoxFamily
import ZilberPink.ComparisonFamilies

/-!
# Arithmetic comparison on the original model

For graph estimates supplied on the original arithmetic model,
both the cover and the graph embedding can be the identity.
The parameter space is a point and the comparison uses just
the first power. Higher powers in the abstract laws are boxes
with additive labels. Only the first power is identified with
actual Hodge orbit dimensions of the given variation.
-/

namespace ZilberPink.Coordinates

open Set Topology Module

namespace IdentityFamily

private theorem projection {a b : ℕ} (h : a ≤ b) : Filtered.ProjectionRanks a b a b := by
  have he : finrank ℂ (Vec a) ≤ finrank ℂ (Vec b) := by simpa using h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp he
  have hr : finrank ℂ f.range = a := by rw [LinearMap.finrank_range_of_inj hf]; simp
  refine ⟨b, b, LinearMap.id, ⊥, f.range, ⊤, ⊥, le_top, ?_⟩
  rw [Submodule.map_id, Submodule.map_id]
  simp [Filtered.Strict, Filtered.rank, hr]

variable {X : Type} [TopologicalSpace X]

private noncomputable def label (f : Subvariety X → ℤ) (S : Set X) : ℤ := by
  classical
  exact if h : IsIrreducible S ∧ IsClosed S then f ⟨S, h.1, h.2⟩ else 0

private theorem label_coe (f : Subvariety X → ℤ) (Z : Subvariety X) : label f (Z : Set X) = f Z := by
  rw [label, dif_pos (And.intro Z.isIrreducible Z.isClosed)]
  rfl

private theorem loci_eq (A : Set X) :
    Graph.loci A = (fun Z : Subvariety X => (Z : Set X)) '' inside A := by
  ext Z
  exact ⟨fun h => ⟨⟨Z, h.1, h.2.1⟩, h.2.2, rfl⟩, by
    rintro ⟨Y, hy, rfl⟩; exact ⟨Y.isIrreducible, Y.isClosed, hy⟩⟩

variable [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (A : Set X)

noncomputable def family : FiberPower.Family Unit X :=
  FiberPower.BoxFamily.family (Graph.loci A) (label V.data.a) (label sdim)

theorem power_one_eq :
    (family V A).power 1 = (fun Z : Subvariety X => FiberPower.box () [(Z : Set X)]) '' inside A := by
  rw [family, FiberPower.BoxFamily.power_one, loci_eq, image_image]

theorem orbit_one (Z : Subvariety X) :
    (family V A).a (FiberPower.box () [(Z : Set X)]) = V.data.a Z :=
  (FiberPower.BoxFamily.total_single _ Z.isIrreducible.nonempty).trans (label_coe _ Z)

theorem dim_one (Z : Subvariety X) : (family V A).dim (FiberPower.box () [(Z : Set X)]) = sdim Z :=
  (FiberPower.BoxFamily.total_single _ Z.isIrreducible.nonempty).trans (label_coe _ Z)

private theorem laws (hs : M.Smooth) : FiberPower.Laws (family V A) := by
  letI := M.t1
  apply FiberPower.BoxFamily.laws (fun _ h => h.1.nonempty)
  · exact fun _ h x hx => ⟨isIrreducible_singleton, isClosed_singleton, singleton_subset_iff.mpr (h.2.2 hx)⟩
  · rw [loci_eq]
    rintro _ ⟨Z, _, rfl⟩ _ ⟨Y, _, rfl⟩ h
    rw [label_coe, label_coe]
    exact V.domain_mono h
  · rw [loci_eq]
    rintro _ ⟨Z, _, rfl⟩
    obtain ⟨x, hx, he⟩ := (V.domain_isGreatest Z).1
    refine ⟨x, hx, ?_⟩
    change label V.data.a (point x : Set X) = label V.data.a (Z : Set X)
    rw [label_coe, label_coe]
    exact le_antisymm (V.domain_mono (singleton_subset_iff.mpr hx))
      ((V.domain_isGreatest (point x)).2 ⟨x, mem_singleton x, he⟩)
  · rw [loci_eq]
    refine ⟨sdim (whole X), ?_⟩
    rintro _ ⟨Z, _, rfl⟩
    rw [label_coe]
    exact (sdim_strictMono hs.1).monotone (le_whole Z)
  · rw [loci_eq]
    rintro _ ⟨Z, _, rfl⟩ _ ⟨Y, _, rfl⟩ h
    rw [label_coe, label_coe]
    exact sdim_strictMono hs.1 h

private def slot (x : X) : FiberPower.Points Unit X := ((), [x])

omit [TopologicalSpace X] [IrreducibleSpace X] in
private theorem box_one (S : Set X) : FiberPower.box () [S] = slot '' S := by
  ext u
  simp [FiberPower.box, FiberPower.step, FiberPower.extend, slot]

private def coordinates (x : X) : PowerCoordinates (FiberPower.Points Unit X) X A where
  ambient := slot '' A
  q u := u.2.headD x
  injective := by
    rintro _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩ h
    exact congrArg slot h
  image := by
    rw [image_image]
    exact image_id' A

omit [IrreducibleSpace X] in
private theorem pull_eq (x : X) (Z : Subvariety X) (hz : Z ∈ inside A) :
    (coordinates A x).pull Z = FiberPower.box () [(Z : Set X)] := by
  rw [box_one]
  ext u
  constructor
  · rintro ⟨⟨y, _, rfl⟩, hy⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hz hy, rfl⟩, hy⟩

variable {A} (hs : M.Smooth) {h : M.StableOverAlgebraics} {B H : Subvariety X → ℕ}
    (e : V.OptimalGraphEstimates h A B H)

private noncomputable def power (x : X) : ArithmeticPower (family V A) where
  X := X
  n := n
  r := r
  M := M
  smooth := hs
  stable := h
  W := V
  A := A
  coordinates := coordinates A x
  loci := by
    change _ = (family V A).power 1
    rw [power_one_eq]
    exact image_congr (fun Z hz => pull_eq A x Z hz)
  orbit := by
    intro Z hz
    rw [pull_eq A x Z hz, orbit_one]
  dim := by
    intro Z hz
    rw [pull_eq A x Z hz, dim_one]
  cost := B
  basisCost := H
  graphs := e

/-- The two maps use the identity on the original base and
there is no fixed contribution to the orbit dimension. -/
noncomputable def ofPower (ha : IsClosed A) (P : ArithmeticPower (family V A)) : ComparisonFamily V A := by
  letI := M.noetherian
  letI : MulAction Unit X := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousConstSMul Unit X := ⟨fun _ => continuous_id⟩
  have hc : IsClosedMap (id : X → X) := fun _ ht => by rwa [image_id]
  have he (Z : Subvariety X) : Graph.embedding (IsEmbedding.id (X := X)) Z = (Z : Set X) := by
    rw [Graph.embedding_apply, image_id, Z.isClosed.closure_eq]
  have hq (Z : Subvariety X) : Cover.q id continuous_id hc Z = Z := SetLike.coe_injective (image_id _)
  refine
    { C := X
      K := Unit
      f := id
      continuous := continuous_id
      closed := hc
      onto := Function.surjective_id
      orbits := fun _ _ h => ⟨(), h⟩
      D := Unit
      B := X
      i := id
      embedding := IsEmbedding.id
      localClosed := by rw [range_id]; exact isClosed_univ.isLocallyClosed
      family := family V A
      b := ()
      fiber := ?_
      dim := ?_
      c := 0
      projection := ?_
      laws := laws V A hs
      components := ?_
      power := P }
  · rw [preimage_id_eq, image_id, id_eq, ha.closure_eq]
    rfl
  · intro Z _
    rw [he]
    exact label_coe _ Z
  · intro Z _ Y _ hlt
    rw [he, he, hq, hq, sub_zero, sub_zero]
    change Filtered.ProjectionRanks (label V.data.a (Z : Set X)) (label V.data.a (Y : Set X)) _ _
    rw [label_coe, label_coe]
    exact projection (Int.ofNat_le.mp (V.domain_mono hlt.le))
  · exact fun j _ Y hY => FiberPower.BoxFamily.components_bound (fun _ h => h.1.nonempty) j Y hY

noncomputable def comparisonOptimal (x : X) : ComparisonFamily V A :=
  ofPower V hs (M.isClosed_of_described
    (Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) e.defined)) (power V hs e x)

noncomputable def comparison (E : V.GraphEstimates h A B H) (x : X) : ComparisonFamily V A :=
  comparisonOptimal V hs E.optimal x

end IdentityFamily

/-- Estimates on optima in the original arithmetic model suffice.
The input need not be irreducible or nonempty. -/
theorem Variation.OptimalGraphEstimates.comparisonFamily {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}
    {h : M.StableOverAlgebraics} {B H : Subvariety X → ℕ}
    (e : V.OptimalGraphEstimates h A B H) (hs : M.Smooth) : Nonempty (ComparisonFamily V A) := by
  obtain ⟨x, _⟩ := (whole X).isIrreducible.nonempty
  exact ⟨IdentityFamily.comparisonOptimal V hs e x⟩

/-- Graph estimates on the original arithmetic model suffice.
The input need not be irreducible or nonempty. -/
theorem Variation.GraphEstimates.comparisonFamily {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}
    {h : M.StableOverAlgebraics} {B H : Subvariety X → ℕ}
    (e : V.GraphEstimates h A B H) (hs : M.Smooth) : Nonempty (ComparisonFamily V A) := by
  obtain ⟨x, _⟩ := (whole X).isIrreducible.nonempty
  exact ⟨IdentityFamily.comparison V hs e x⟩

theorem Variation.comparisonFamily_singleton {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hs : M.Smooth) (h : M.StableOverAlgebraics) {x : X} (hx : M.AlgebraicPoint x) :
    Nonempty (ComparisonFamily V {x}) :=
  (V.graphEstimates_singleton h hx).comparisonFamily hs

theorem Variation.exists_comparisonFamily_singleton {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hs : M.Smooth) (h : M.StableOverAlgebraics) :
    ∃ x, M.AlgebraicPoint x ∧ Nonempty (ComparisonFamily V {x}) := by
  obtain ⟨x, hx, e⟩ := V.exists_graphEstimates_singleton h
  exact ⟨x, hx, e.comparisonFamily hs⟩

end ZilberPink.Coordinates
