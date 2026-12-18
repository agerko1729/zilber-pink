import ZilberPink.OrbitRank

/-!
# From local rank maxima to a comparison on nested subvarieties

On a plot the largest point-group dimension is attained densely.
Suppose the orbit dimension takes its maximum wherever the group
dimension does. A nonempty relatively open piece of the plot whose
image lies in the image of a second plot then bounds both maxima
by those on the second plot. Connectedness propagates the bounds.

The local rank statement and the existence of suitable connected
covers are hypotheses here. The plot dimensions can vary. The plots
need not be injective, and no marking on their union is required.
-/

namespace ZilberPink.Coordinates

open Set

/-- The restriction of a parametrization to a subset of a complex
coordinate space. Regularity is only needed to obtain local ranks. -/
structure PlotRegion (X : Type*) where
  d : ℕ
  f : Vec d → X
  U : Set (Vec d)

variable {X : Type*}

/-- Some nonempty relatively open part of the first plot maps into
the image of the second. This condition is directional. -/
def PlotRegion.overlaps (P Q : PlotRegion X) : Prop :=
  ∃ O : Set P.U, IsOpen O ∧ O.Nonempty ∧ ∀ t ∈ O, P.f t ∈ Q.f '' Q.U

/-- Paths of directed overlaps connect every ordered pair of plots.
In particular this holds for a connected graph of mutual overlaps. -/
structure ConnectedPlotCover (Y : Set X) where
  index : Type
  chart : index → PlotRegion X
  union_eq : (⋃ i, (chart i).f '' (chart i).U) = Y
  connected : ∀ i j, Relation.ReflTransGen (fun k l => (chart k).overlaps (chart l)) i j

namespace ConnectedPlotCover

variable {Y : Set X} (C : ConnectedPlotCover Y)

theorem lands (i : C.index) {t : Vec (C.chart i).d} (ht : t ∈ (C.chart i).U) :
    (C.chart i).f t ∈ Y := C.union_eq.subset (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)

theorem covers {x : X} (hx : x ∈ Y) :
    ∃ i, ∃ t ∈ (C.chart i).U, (C.chart i).f t = x :=
  mem_iUnion.mp (C.union_eq.symm ▸ hx)


/-- The overlap paths of a cover by nonempty opens of a connected
source exist without any finiteness assumption on the cover. -/
theorem connected_of_open_cover {S ι : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    (W : ι → Set S) (ho : ∀ i, IsOpen (W i)) (hne : ∀ i, (W i).Nonempty)
    (hall : ∀ s, ∃ i, s ∈ W i) (R : ι → ι → Prop)
    (edge : ∀ i j, (W i ∩ W j).Nonempty → R i j) (i j : ι) :
    Relation.ReflTransGen R i j := by
  by_contra hn
  let T := {k | Relation.ReflTransGen R i k}
  let U := ⋃ k ∈ T, W k
  let V := ⋃ k ∈ Tᶜ, W k
  have hu : IsOpen U := isOpen_biUnion (fun k _ => ho k)
  have hv : IsOpen V := isOpen_biUnion (fun k _ => ho k)
  have hs : univ ⊆ U ∪ V := by
    intro x _
    obtain ⟨k, hk⟩ := hall x
    by_cases ht : k ∈ T
    · exact Or.inl (mem_iUnion₂.mpr ⟨k, ht, hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k, ht, hk⟩)
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨y, hy⟩ := hne j
  obtain ⟨z, _, hzu, hzv⟩ := isPreconnected_univ U V hu hv hs
    ⟨x, mem_univ x, mem_iUnion₂.mpr ⟨i, Relation.ReflTransGen.refl, hx⟩⟩
    ⟨y, mem_univ y, mem_iUnion₂.mpr ⟨j, hn, hy⟩⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hzu
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hzv
  exact hl (Relation.ReflTransGen.tail hk (edge k l ⟨z, hzk, hzl⟩))

/-- An ordinary atlas on a connected space mapping onto the target
supplies the required paths of overlaps. For singular inputs this
allows charts on a resolution. The composite maps into the target
can identify points or collapse a positive-dimensional subset. -/
def of_source {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    (π : S → X) (hπ : range π = Y) {ι : Type} (P : ι → PlotRegion X)
    (φ : ∀ i, (P i).U → S) (hc : ∀ i, Continuous (φ i))
    (ho : ∀ i, IsOpen (range (φ i))) (hne : ∀ i, ((P i).U).Nonempty)
    (hall : ∀ s, ∃ i, s ∈ range (φ i)) (he : ∀ i t, π (φ i t) = (P i).f t) :
    ConnectedPlotCover Y where
  index := ι
  chart := P
  union_eq := by
    ext x
    rw [mem_iUnion, ← hπ]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨φ i ⟨t, ht⟩, he i ⟨t, ht⟩⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨i, t, rfl⟩ := hall s
      exact ⟨i, t, t.property, (he i t).symm⟩
  connected := by
    apply connected_of_open_cover (fun i => range (φ i)) ho _ hall
    · rintro i j ⟨s, ⟨u, rfl⟩, h⟩
      refine ⟨(φ i) ⁻¹' range (φ j), (ho j).preimage (hc i), ⟨u, h⟩, ?_⟩
      rintro t ⟨v, hv⟩
      exact ⟨v, v.property, (he j v).symm.trans ((congrArg π hv).trans (he i t))⟩
    · intro i
      obtain ⟨t, ht⟩ := hne i
      exact ⟨φ i ⟨t, ht⟩, mem_range_self _⟩

end ConnectedPlotCover

namespace Variation

variable [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

noncomputable abbrev dimPointLie (x : X) : ℕ := Module.finrank ℂ (V.pointLieSpace x)

/-- The group and orbit bounds for one parametrized region. Every
point of maximal group dimension also has maximal orbit dimension. -/
def LocalRanks {d : ℕ} (f : Vec d → X) (U : Set (Vec d)) : Prop :=
  ∃ (g : ℕ) (a : ℤ),
    (∀ t ∈ U, V.dimPointLie (f t) ≤ g ∧ V.pointOrbitRank (f t) ≤ a ∧
      (V.dimPointLie (f t) = g → V.pointOrbitRank (f t) = a)) ∧
    Dense {t : U | V.dimPointLie (f t) = g}

/-- The geometric condition needed on the larger subvariety. -/
def HasRankCover (Y : Subvariety X) : Prop :=
  ∃ C : ConnectedPlotCover (Y : Set X), ∀ i, V.LocalRanks (C.chart i).f (C.chart i).U

variable [IrreducibleSpace X] {Y : Subvariety X}

/-- Every point of Y has both ranks bounded by a point of S. -/
def RanksDominated (Y : Subvariety X) (S : Set X) : Prop :=
  S ⊆ (Y : Set X) ∧ ∀ x ∈ (Y : Set X), ∃ y ∈ S,
    V.dimPointLie x ≤ V.dimPointLie y ∧ V.pointOrbitRank x ≤ V.pointOrbitRank y

omit [IrreducibleSpace X] in
theorem ranksDominated_self (Y : Subvariety X) : V.RanksDominated Y (Y : Set X) :=
  ⟨Subset.rfl, fun x hx => ⟨x, hx, le_rfl, le_rfl⟩⟩

/-- A subset controlling the two ranks suffices for propagation. -/
theorem ranks_on_subset_charts {S : Set X} (hS : V.RanksDominated Y S)
    (C : ConnectedPlotCover S)
    (h : ∀ i, V.LocalRanks (C.chart i).f (C.chart i).U) (i : C.index) :
    (∀ t ∈ (C.chart i).U, V.dimPointLie ((C.chart i).f t) ≤ V.data.g Y ∧
      V.pointOrbitRank ((C.chart i).f t) ≤ V.data.a Y ∧
      (V.dimPointLie ((C.chart i).f t) = V.data.g Y →
        V.pointOrbitRank ((C.chart i).f t) = V.data.a Y)) ∧
    Dense {t : (C.chart i).U | V.dimPointLie ((C.chart i).f t) = V.data.g Y} := by
  choose g a hb hd using h
  have edge : ∀ k l, (C.chart k).overlaps (C.chart l) → g k ≤ g l ∧ a k ≤ a l := by
    rintro k l ⟨O, ho, hne, hsub⟩
    obtain ⟨t, ht, hO⟩ := (hd k).exists_mem_open ho hne
    have ha := (hb k t t.property).2.2 ht
    obtain ⟨u, hu, he⟩ := hsub t hO
    have hh := hb l u hu
    rw [he] at hh
    exact ⟨ht.symm.le.trans hh.1, ha.symm.le.trans hh.2.1⟩
  have path : ∀ k l, g k ≤ g l ∧ a k ≤ a l := by
    intro k l
    have hpath := C.connected k l
    induction hpath with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | tail _ e ih =>
      obtain ⟨hg, ha⟩ := edge _ _ e
      exact ⟨ih.1.trans hg, ih.2.trans ha⟩
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨y, hy, _⟩ := hS.2 x hx
  obtain ⟨j, t, ht, _⟩ := C.covers hy
  haveI : Nonempty (C.chart j).U := ⟨⟨t, ht⟩⟩
  obtain ⟨u, hu⟩ := (hd j).nonempty
  have hY := hS.1 (C.lands j u.property)
  have hu' := (hb j u u.property).2.2 hu
  have hg : g i = V.data.g Y := by
    apply le_antisymm
    · exact (path i j).1.trans ((V.group_isGreatest Y).2 ⟨_, hY, hu⟩)
    · obtain ⟨x, hx, he⟩ := (V.group_isGreatest Y).1
      obtain ⟨y, hy, hy'⟩ := hS.2 x hx
      obtain ⟨k, v, hv, rfl⟩ := C.covers hy
      exact (he.symm.le.trans hy'.1).trans ((hb k v hv).1.trans (path k i).1)
  have ha : a i = V.data.a Y := by
    apply le_antisymm
    · exact (path i j).2.trans ((V.domain_isGreatest Y).2 ⟨_, hY, hu'⟩)
    · obtain ⟨x, hx, he⟩ := (V.domain_isGreatest Y).1
      obtain ⟨y, hy, hy'⟩ := hS.2 x hx
      obtain ⟨k, v, hv, rfl⟩ := C.covers hy
      exact (he.symm.le.trans hy'.2).trans ((hb k v hv).2.1.trans (path k i).2)
  rw [← hg, ← ha]
  exact ⟨hb i, hd i⟩

/-- The two maxima are intrinsic to the union. The points attaining
the global group maximum are dense even in each plot's source. -/
theorem global_ranks_on_charts (C : ConnectedPlotCover (Y : Set X))
    (h : ∀ i, V.LocalRanks (C.chart i).f (C.chart i).U) (i : C.index) :
    (∀ t ∈ (C.chart i).U, V.dimPointLie ((C.chart i).f t) ≤ V.data.g Y ∧
      V.pointOrbitRank ((C.chart i).f t) ≤ V.data.a Y ∧
      (V.dimPointLie ((C.chart i).f t) = V.data.g Y →
        V.pointOrbitRank ((C.chart i).f t) = V.data.a Y)) ∧
    Dense {t : (C.chart i).U | V.dimPointLie ((C.chart i).f t) = V.data.g Y} :=
  V.ranks_on_subset_charts (V.ranksDominated_self Y) C h i

theorem orbit_of_max_group (h : V.HasRankCover Y) {x : X} (hx : x ∈ (Y : Set X))
    (hg : V.dimPointLie x = V.data.g Y) : V.pointOrbitRank x = V.data.a Y := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨i, t, ht, rfl⟩ := C.covers hx
  exact ((V.global_ranks_on_charts C hc i).1 t ht).2.2 hg

/-- Equal group dimensions on nested subvarieties imply equal orbit
dimensions. No cover of the smaller subvariety is needed. -/
theorem domain_eq_of_rankCover (h : V.HasRankCover Y) {Z : Subvariety X}
    (hle : Z ≤ Y) (hg : V.data.g Z = V.data.g Y) : V.data.a Z = V.data.a Y := by
  apply le_antisymm (V.domain_mono hle)
  obtain ⟨x, hx, he⟩ := (V.group_isGreatest Z).1
  exact (V.domain_isGreatest Z).2 ⟨x, hx, V.orbit_of_max_group h (hle hx) (he.trans hg)⟩

end Variation
end ZilberPink.Coordinates
