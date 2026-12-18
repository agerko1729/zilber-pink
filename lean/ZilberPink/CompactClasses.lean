import ZilberPink.ClassImage
import ZilberPink.SmoothCurves

/-!
# A finite cover of the bounded classes on a compact base

For each bound there are finitely many pieces joined by class
steps. Their projections have local holomorphic equations.
On a smooth compact curve those projections are algebraic.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d K : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- Classes reachable from the prescribed coordinates in a patch. -/
def classPart (K : ℕ) (i : X) (v : Vec r) : Set (V.BoundedClass K) :=
  {q | ∃ p, p.chart = i ∧ p.v = v ∧ Relation.ReflTransGen (V.ClassStep K) p q}

theorem classPart_invariant (i : X) (v : Vec r) (p q : V.BoundedClass K) (h : V.ClassStep K p q)
    (hp : p ∈ V.classPart K i v) : q ∈ V.classPart K i v := by
  obtain ⟨a, ha, ha', ha''⟩ := hp
  exact ⟨a, ha, ha', ha''.tail h⟩

theorem classPart_connected {i : X} {v : Vec r} {p q : V.BoundedClass K}
    (hp : p ∈ V.classPart K i v) (hq : q ∈ V.classPart K i v) :
    Relation.ReflTransGen (V.ClassStep K) p q := by
  obtain ⟨a, ha, ha', ha''⟩ := hp
  obtain ⟨b, hb, hb', hb''⟩ := hq
  have h : V.ClassStep K a b := Or.inl ⟨ha.trans hb.symm, ha'.trans hb'.symm⟩
  exact ((reverse_class_steps ha'').tail h).trans hb''

theorem finite_classParts_near (hw : V.weight = 0) (hs : M.SmoothOfDim d) (K : ℕ) (x : X) :
    ∃ T : Finset (Vec r), M.Near x (fun y => ∀ p : V.BoundedClass K, p.x = y →
      ∃ v ∈ T, p ∈ V.classPart K x v) := by
  obtain ⟨A⟩ := hs.exists_local_plot x
  have hi : A.g 0 ∈ V.patch x := A.center.symm ▸ V.covers x
  obtain ⟨T, ht⟩ := V.finite_classes_on_plot hw K A.plot hi
  refine ⟨T, A.near_of_eventually ?_⟩
  filter_upwards [ht, A.plot.eventually_of_near (V.openPatch x _ hi)] with t ht hmem p hp
  obtain ⟨q, hq, hqi, he⟩ := p.exists_rechart (hp.symm ▸ hmem)
  exact ⟨q.v, ht q (hq.trans hp) hqi, q, hqi, rfl, Relation.ReflTransGen.single he.symm⟩

/-- Local finiteness and compactness suffice for a finite cover
of the class space by invariant pieces. -/
theorem finite_classParts_of_compact (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (hk : M.ClassicallyCompact) (K : ℕ) :
    ∃ F : Finset (Set (V.BoundedClass K)), (∀ p, ∃ C ∈ F, p ∈ C) ∧
      ∀ C ∈ F, ∃ i v, C = V.classPart K i v := by
  classical
  choose T hT using fun x => V.finite_classParts_near hw hs K x
  let U := fun x => {y | ∀ p : V.BoundedClass K, p.x = y → ∃ v ∈ T x, p ∈ V.classPart K x v}
  obtain ⟨S, hS⟩ := hk U hT
  refine ⟨S.biUnion (fun x => (T x).image (V.classPart K x)), ?_, ?_⟩
  · intro p
    obtain ⟨x, hx, hp⟩ := hS p.x
    obtain ⟨v, hv, he⟩ := hp p rfl
    exact ⟨_, Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hv⟩, he⟩
  · intro C hC
    obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨x, v, rfl⟩

/-- On a compact smooth base the only remaining condition
for bounded components is closedness of these projections. -/
theorem boundedComponents_iff_of_compact (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (hk : M.ClassicallyCompact) :
    V.HasBoundedComponents ↔ ∀ K i v, IsClosed (BoundedClass.x '' V.classPart K i v) := by
  constructor
  · exact fun h K i v => h.isClosed_image _ (V.classPart_invariant i v)
  · intro h K
    obtain ⟨F, hcov, hF⟩ := V.finite_classParts_of_compact hw hs hk K
    refine ⟨F, hcov, fun C hC => ?_⟩
    obtain ⟨i, v, rfl⟩ := hF C hC
    exact ⟨h K i v, fun _ hp _ hq => V.classPart_connected hp hq⟩

theorem boundedComponents_of_compact_curve [IrreducibleSpace X] (hw : V.weight = 0)
    (hs : M.Smooth) (hd : sdim (whole X) = 1) (hk : M.ClassicallyCompact) :
    V.HasBoundedComponents := by
  have hd' : (Order.height (whole X)).toNat = 1 := by
    unfold sdim at hd
    omega
  refine (V.boundedComponents_iff_of_compact hw hs.2 hk).mpr fun K i v => ?_
  exact ProjectiveModel.PlotAnalyticSet.isClosed_of_compact_curve
    (V.analytic_class_image hw (V.classPart K i v) (V.classPart_invariant i v))
    (hd' ▸ hs.2) (hs.2.analyticCover M.classicallyConnected) hk

theorem boundedComponents_of_projective_curve [IrreducibleSpace X] (hw : V.weight = 0)
    (hs : M.Smooth) (hd : sdim (whole X) = 1) (hp : M.Projective) : V.HasBoundedComponents :=
  V.boundedComponents_of_compact_curve hw hs hd hp.classicallyCompact

end ZilberPink.Coordinates.Variation
