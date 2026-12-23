import ZilberPink.Isolation.Rank

/-!
# Special and optimal subvarieties on finitely many sections
-/

/-!
## Detecting relative special subvarieties on finitely many sections

On a closed irreducible input, one finite collection of sections
works for all subvarieties with strict orbit growth under
enlargement. Each gives a distinct point on a section of the
complementary dimension. The section retains the generic orbit
rank of the input and has full period dimension.
-/

namespace ZilberPink.Coordinates.RankSections

open Set CodimensionTest OrbitLoss
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "Var" => Subvariety B.X
local notation "S" => whole B.X

def relative (Y : Var) : Set Var := {Z | Z ≤ Y ∧ OrbitGrowth V Z Y}

theorem relative_whole : relative (B := B) V S = V.data.special := by
  ext Z
  constructor
  · exact fun hz W hw he => (hz.2 W (le_whole W) hw).ne (V.domain_eq_smooth B.smooth hw.le he.symm)
  exact fun h => ⟨le_whole Z, fun _ _ hl => V.domain_lt_of_special_smooth B.smooth h hl⟩

theorem countable_relative (Y : Var) : (relative V Y).Countable := by
  letI := B.M.noetherian
  have hc := V.countable_special_smooth B.smooth (V.closedTransported B.smooth)
  refine (hc.biUnion fun W _ => (finite_maximalMembers_inside (Y.isClosed.inter W.isClosed)).countable).mono ?_
  rintro Z ⟨hz, hg⟩
  obtain ⟨W, hw, hzw, he⟩ := V.exists_special_above B.smooth.1 Z
  refine mem_iUnion₂.mpr ⟨W, hw, subset_inter hz hzw, fun T ht hlt => ?_⟩
  have ha := V.domain_eq_smooth B.smooth hzw he.symm
  exact (hg T (ht.trans inter_subset_left) hlt).not_ge ((V.domain_mono (ht.trans inter_subset_right)).trans_eq ha.symm)

variable {Y W T : Subvariety B.X} {x : B.X}

theorem exists_relative (h : W ≤ Y) :
    ∃ Z ∈ relative V Y, W ≤ Z ∧ V.data.a Z = V.data.a W := by
  let H := {Z : Var | Z ≤ Y ∧ V.data.a Z = V.data.a W}
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨Z, ⟨⟨hl, he⟩, hm⟩, hw⟩ := exists_maximal_above sdim H (sdim Y)
    (fun _ hz => inc.monotone hz.1) (fun _ _ _ _ hlt => inc hlt) (show W ∈ H from ⟨h, rfl⟩)
  exact ⟨Z, ⟨hl, fun T ht hlt => lt_of_le_of_ne (V.domain_mono hlt.le)
    (fun ha => hm T ⟨ht, ha.symm.trans he⟩ hlt)⟩, hw, he⟩

/-- Every relative special through the marked point contains
the original member. Intersections at the point obey the source
dimension bound of the cut. -/
structure Section (Y W T : Var) (x : B.X) : Prop where
  member : W ∈ relative V Y
  cut : CommonCuts.Section (relative V Y) Y W T x
  minimal : ∀ Z ∈ relative V Y, x ∈ (Z : Set B.X) → W ≤ Z
  ambient : ∀ Z ∈ V.data.special, x ∈ (Z : Set B.X) → W ≤ Z

variable {V}

theorem Section.control (h : Section V Y W T x) {R : Var} (hr : R ≤ T) (hx : x ∈ (R : Set B.X)) :
    ∃ Z ∈ relative V Y, W ≤ Z ∧ R ≤ Z ∧ V.data.a Z = V.data.a R ∧ sdim R + sdim W ≤ sdim Z := by
  obtain ⟨Z, hz, he, ha⟩ := exists_relative V (hr.trans h.cut.le_input)
  exact ⟨Z, hz, h.minimal Z hz (he hx), he, ha, h.cut.bound Z hz R hr he hx⟩

theorem Section.rank (h : Section V Y W T x) : V.data.a T = V.data.a Y := by
  obtain ⟨Z, hz, _, _, ha, hd⟩ := h.control le_rfl h.cut.mem_section
  have he := h.cut.dim
  have hzy := hz.1.eq_or_lt.resolve_right fun hl => (sdim_strictMono B.smooth.1 hl).not_ge (he ▸ hd)
  exact ha.symm.trans (congrArg _ hzy)

theorem Section.point_rank (h : Section V Y W T x) : V.data.a (point x) = V.data.a W := by
  have hl : point x ≤ T := singleton_subset_iff.mpr h.cut.mem_section
  obtain ⟨Z, _, hw, _, ha, _⟩ := h.control hl rfl
  exact le_antisymm (V.domain_mono (singleton_subset_iff.mpr h.cut.mem_member)) ((V.domain_mono hw).trans_eq ha)

theorem Section.height (h : Section V Y W T x) : V.intrinsicHeight (point x) = V.intrinsicHeight W := by
  have hw : point x ≤ W := singleton_subset_iff.mpr h.cut.mem_member
  exact V.intrinsicHeight_eq_of_group B.smooth hw (V.group_eq_of_domain_eq_smooth B.smooth hw h.point_rank)

theorem Section.control_strict (h : Section V Y W T x) {R : Var} (hr : R ≤ T) (hx : point x < R) :
    ∃ Z ∈ relative V Y, W < Z ∧ V.data.a Z = V.data.a R ∧ sdim R + sdim W ≤ sdim Z := by
  obtain ⟨Z, hz, hw, _, ha, hd⟩ := h.control hr (hx.le rfl)
  have he := sdim_strictMono B.smooth.1 hx
  rw [B.point_dim] at he
  exact ⟨Z, hz, lt_of_le_of_ne hw (ne_of_apply_ne sdim (by omega)), ha, hd⟩

theorem Section.point_relative (h : Section V Y W T x) : point x ∈ relative V T := by
  refine ⟨singleton_subset_iff.mpr h.cut.mem_section, fun R hr hx => ?_⟩
  obtain ⟨Z, hz, hw, ha, _⟩ := h.control_strict hr hx
  rw [h.point_rank, ← ha]
  exact h.member.2 Z hz.1 hw

theorem Section.period (h : Section V Y W T x) : V.data.p T = sdim T := by
  have hb := relative_fiber V h.point_relative.1 h.point_relative.2
  rw [B.point_dim, V.period_point, sub_self] at hb
  exact le_antisymm (V.period_le_sdim T) (sub_nonpos.mp hb)

variable (V)

/-- One common finite family and one injective assignment work
independently of any subsequent rank or defect threshold. -/
theorem exists_sections (Y : Var) : ∃ F : Set Var, F.Finite ∧
    (∀ T ∈ F, T ≤ Y ∧ V.data.a T = V.data.a Y ∧ V.data.p T = sdim T) ∧
    ∃ f : Var → B.X, InjOn f (relative V Y) ∧ ∀ W ∈ relative V Y, ∃ T ∈ F, Section V Y W T (f W) := by
  letI := B.M.noetherian
  let A := relative V Y
  let K := A ∪ V.data.special
  let H := A ∪ ⋃ W ∈ A, ⋃ Z ∈ K, maximalMembers (inside ((W : Set B.X) ∩ (Z : Set B.X)))
  have hc := countable_relative V Y
  have hk : K.Countable := hc.union (V.countable_special_smooth B.smooth (V.closedTransported B.smooth))
  have hH : H.Countable := hc.union (hc.biUnion fun W _ => hk.biUnion fun Z _ =>
    (finite_maximalMembers_inside (W.isClosed.inter Z.isClosed)).countable)
  obtain ⟨F, hF, hh⟩ := CommonCuts.exists_sections hH Y
  let G := {T ∈ F | T ≤ Y ∧ V.data.a T = V.data.a Y ∧ V.data.p T = sdim T}
  have hex (W : Var) : ∃ x, W ∈ A → ∃ T ∈ G, Section V Y W T x := by
    by_cases hw : W ∈ A
    swap
    · exact ⟨Classical.arbitrary _, fun h => (hw h).elim⟩
    obtain ⟨T, ht, x, h⟩ := hh W (Or.inl hw) hw.1
    have hmin (Z : Var) (hz : Z ∈ K) (hx : x ∈ (Z : Set B.X)) : W ≤ Z := by
      obtain ⟨R, hr, hxR⟩ := exists_maximal_inside (W.isClosed.inter Z.isClosed)
        (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨h.mem_member, hx⟩)
      have hrH : R ∈ H := Or.inr (mem_iUnion₂.mpr ⟨W, hw, mem_iUnion₂.mpr ⟨Z, hz, hr⟩⟩)
      have hd := h.bound R hrH (point x) (singleton_subset_iff.mpr h.mem_section) hxR rfl
      rw [B.point_dim, zero_add] at hd
      have he := (show R ≤ W from hr.1.trans inter_subset_left).eq_or_lt.resolve_right
        (fun hl => (sdim_strictMono B.smooth.1 hl).not_ge hd)
      exact he ▸ hr.1.trans inter_subset_right
    have hs : Section V Y W T x :=
      ⟨hw, ⟨h.le_input, h.mem_section, h.mem_member, h.dim, fun Z hz => h.bound Z (Or.inl hz)⟩,
        fun Z hz => hmin Z (Or.inl hz), fun Z hz => hmin Z (Or.inr hz)⟩
    exact ⟨x, fun _ => ⟨T, ⟨ht, h.le_input, hs.rank, hs.period⟩, hs⟩⟩
  choose f hf using hex
  refine ⟨G, hF.subset (fun _ h => h.1), fun _ h => h.2, f, ?_, hf⟩
  intro W hw Z hz he
  obtain ⟨_, _, hW⟩ := hf W hw
  obtain ⟨_, _, hZ⟩ := hf Z hz
  exact le_antisymm (hW.minimal Z hz (he.symm ▸ hZ.cut.mem_member)) (hZ.minimal W hw (he ▸ hW.cut.mem_member))

end
end ZilberPink.Coordinates.RankSections

/-!
## Point tests on finitely many sections of a fixed variation

One collection of sections works simultaneously for all rank
thresholds, maximal source-defect drops and source optima. The
rank test is an equivalence. The other two tests are sufficient
for finiteness on the given input.
-/

namespace ZilberPink.Coordinates.RankSections

open Set OrbitLoss
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "Var" => Subvariety B.X
local notation "S" => whole B.X

def excessive (Y : Var) : Set Var := {W | W ≤ Y ∧ V.data.e W < V.data.e Y}

def Sections (Y : Var) (F : Set Var) : Prop :=
  F.Finite ∧ (∀ T ∈ F, T ≤ Y ∧ V.data.a T = V.data.a Y ∧ V.data.p T = sdim T) ∧
  ∃ f : Var → B.X, InjOn f (relative V Y) ∧ ∀ W ∈ relative V Y, ∃ T ∈ F, Section V Y W T (f W)

theorem sections_exist (Y : Var) : ∃ F, Sections V Y F := exists_sections V Y

variable {V} {Y W T : Subvariety B.X} {x : B.X} {q : ℤ} {F : Set (Subvariety B.X)}

theorem relative_of_maximal_below (h : W ∈ maximalMembers (belowIn V q Y)) : W ∈ relative V Y :=
  ⟨h.1.1, fun Z hz hw => h.1.2.trans_le (le_of_not_gt fun he => h.2 Z ⟨hz, he⟩ hw)⟩

theorem relative_of_optimal (h : W ∈ optima V.data.e (inside (Y : Set B.X))) : W ∈ relative V Y :=
  ⟨h.1, CodimensionTest.orbit_growth_source h Subset.rfl⟩

theorem optimal_of_excessive (h : W ∈ maximalMembers (excessive V Y)) :
    W ∈ optima V.data.e (inside (Y : Set B.X)) :=
  ⟨h.1.1, fun Z hz hw => h.1.2.trans_le (le_of_not_gt fun he => h.2 Z ⟨hz, he⟩ hw)⟩

theorem Section.isolated (hs : Section V Y W T x) (h : W ∈ maximalMembers (belowIn V q Y)) :
    x ∈ isolatedBelow V q T := by
  refine ⟨hs.cut.mem_section, ?_, fun R hr hx ha => ?_⟩
  · rw [← V.domain_point x, hs.point_rank]
    exact h.1.2
  have hl : point x ≤ R := singleton_subset_iff.mpr hx
  rcases hl.eq_or_lt with he | hh
  · exact he.symm
  obtain ⟨Z, hz, hw, he, _⟩ := hs.control_strict hr hh
  exact (h.2 Z ⟨hz.1, he.trans_lt ha⟩ hw).elim

theorem Section.defect (hs : Section V Y W T x) :
    V.data.e T - V.data.e (point x) = V.data.e Y - V.data.e W := by
  simp only [Variation.source_defect_sdim, B.point_dim, hs.point_rank, hs.rank]
  have hd := hs.cut.dim
  omega

theorem Section.optimal (hs : Section V Y W T x) (h : W ∈ optima V.data.e (inside (Y : Set B.X))) :
    point x ∈ optima V.data.e (inside (T : Set B.X)) := by
  refine ⟨hs.point_relative.1, fun R hr hx => ?_⟩
  obtain ⟨Z, hz, hw, he, hd⟩ := hs.control_strict hr hx
  have ho := h.2 Z hz.1 hw
  simp only [Variation.source_defect_sdim] at ho ⊢
  rw [B.point_dim, hs.point_rank]
  omega

theorem Section.maximal_source (hs : Section V Y W T x) (h : W ∈ maximalMembers (excessive V Y)) :
    x ∈ V.maximalDropsIn T := by
  have hd := hs.defect
  have hl := h.1.2
  refine ⟨hs.cut.mem_section, by omega, fun R hr hx ha => ?_⟩
  have hrx : point x ≤ R := singleton_subset_iff.mpr hx
  rcases hrx.eq_or_lt with he | hh
  · exact he.symm
  obtain ⟨Z, hz, hw, he, hdim⟩ := hs.control_strict hr hh
  refine (h.2 Z ⟨hz.1, ?_⟩ hw).elim
  have ht := hs.cut.dim
  simp only [Variation.source_defect_sdim] at ha ⊢
  rw [hs.rank] at ha
  omega

theorem Sections.finite_of_points (h : Sections V Y F) {A : Set Var} (ha : A ⊆ relative V Y)
    (P : Var → Set B.X) (hp : ∀ T ∈ F, (P T).Finite)
    (ht : ∀ W ∈ A, ∀ T ∈ F, ∀ x, Section V Y W T x → x ∈ P T) : A.Finite := by
  obtain ⟨hf, _, f, hi, hm⟩ := h
  apply Set.Finite.of_finite_image _ (hi.mono ha)
  refine (hf.biUnion hp).subset ?_
  rintro _ ⟨W, hw, rfl⟩
  obtain ⟨T, hT, hs⟩ := hm W (ha hw)
  exact mem_iUnion₂.mpr ⟨T, hT, ht W hw T hT (f W) hs⟩

theorem Sections.finite_optima (h : Sections V Y F)
    (hp : ∀ T ∈ F, {x | point x ∈ optima V.data.e (inside (T : Set B.X))}.Finite) :
    (optima V.data.e (inside (Y : Set B.X))).Finite :=
  h.finite_of_points (fun _ => relative_of_optimal) _ hp (fun _ hw _ _ _ hs => hs.optimal hw)

theorem Sections.finite_excessive (h : Sections V Y F)
    (hp : ∀ T ∈ F, (V.maximalDropsIn T).Finite) : (maximalMembers (excessive V Y)).Finite :=
  h.finite_of_points (fun _ hw => relative_of_optimal (optimal_of_excessive hw)) _ hp
    (fun _ hw _ _ _ hs => hs.maximal_source hw)

theorem Sections.finite_below (h : Sections V Y F) (hp : ∀ T ∈ F, (isolatedBelow V q T).Finite) :
    (maximalMembers (belowIn V q Y)).Finite :=
  h.finite_of_points (fun _ => relative_of_maximal_below) _ hp (fun _ hw _ _ _ hs => hs.isolated hw)

theorem Sections.closed_iff (h : Sections V Y F) (q : ℤ) :
    IsClosed (rankBelow V q ∩ (Y : Set B.X)) ↔ ∀ T ∈ F, (isolatedBelow V q T).Finite := by
  letI := B.M.noetherian
  constructor
  · intro hc T ht
    let G := maximalMembers (inside ((T : Set B.X) ∩ (rankBelow V q ∩ (Y : Set B.X))))
    have hg : G.Finite := finite_maximalMembers_inside (T.isClosed.inter hc)
    have hi : Function.Injective (point : B.X → Var) := fun _ _ he => he.le rfl
    refine (hg.preimage hi.injOn).subset ?_
    rintro x ⟨hx, hl, hm⟩
    refine ⟨singleton_subset_iff.mpr ⟨hx, hl, (h.2.1 T ht).1 hx⟩, fun Z hZ hlt => ?_⟩
    obtain ⟨z, hz, he⟩ := (V.domain_isGreatest Z).1
    exact hlt.ne' (hm Z (hZ.trans inter_subset_left) (hlt.le rfl) (he ▸ (hZ hz).2.1))
  intro hp
  have he : rankBelow V q ∩ (Y : Set B.X) = locus (maximalMembers (belowIn V q Y)) := by
    ext x
    constructor
    · rintro ⟨hx, hxY⟩
      have hd : point x ∈ belowIn V q Y := ⟨singleton_subset_iff.mpr hxY, (V.domain_point x).trans_lt hx⟩
      have inc := sdim_strictMono B.smooth.1
      obtain ⟨W, hw, hl⟩ := exists_maximal_above sdim (belowIn V q Y) (sdim Y)
        (fun _ h => inc.monotone h.1) (fun _ _ _ _ hl => inc hl) hd
      exact mem_iUnion₂.mpr ⟨W, hw, hl rfl⟩
    intro hx
    obtain ⟨W, hw, hxW⟩ := mem_iUnion₂.mp hx
    exact ⟨((V.domain_isGreatest W).2 ⟨x, hxW, rfl⟩).trans_lt hw.1.2, hw.1.1 hxW⟩
  rw [he]
  exact (h.finite_below hp).isClosed_biUnion fun W _ => W.isClosed

theorem Sections.strict_iff (h : Sections (B := B) V S F) :
    IsClosed (strictDrops (B := B) V) ↔ ∀ T ∈ F, (isolatedDrops V T).Finite := by
  have he := h.closed_iff (V.data.a S)
  change IsClosed (strictDrops (B := B) V ∩ univ) ↔ _ at he
  rw [inter_univ] at he
  rw [he]
  constructor
  · intro hp T ht
    rw [isolatedDrops, (h.2.1 T ht).2.1]
    exact hp T ht
  intro hp T ht
  rw [← (h.2.1 T ht).2.1]
  exact hp T ht

/-- Only sections of strictly smaller dimension than the period
image can be needed by positive-period maximal proper specials. -/
theorem Sections.finite_positive (h : Sections (B := B) V S F)
    (hp : ∀ T ∈ F, sdim T < V.data.p S → (isolatedDrops V T).Finite) :
    {W ∈ maximalMembers (properSpecial (B := B) V) | 0 < V.data.p W}.Finite := by
  rw [← maximal_below_whole]
  let P := fun T : Var => {x ∈ isolatedDrops V T | sdim T < V.data.p S}
  refine h.finite_of_points (fun _ hw => relative_of_maximal_below hw.1) P ?_ ?_
  · intro T ht
    by_cases hd : sdim T < V.data.p S
    · exact (hp T ht hd).subset fun _ hx => hx.1
    exact finite_empty.subset fun _ hx => (hd hx.2).elim
  rintro W ⟨hw, hw'⟩ T _ x hs
  have hd := CodimensionTest.relative_fiber V hs.member.1 hs.member.2
  have he := hs.cut.dim
  refine ⟨?_, by omega⟩
  rw [isolatedDrops, hs.rank]
  exact hs.isolated hw

end
end ZilberPink.Coordinates.RankSections
