import ZilberPink.Isolation.Sections

/-!
# Common sections for maximal atypical subvarieties
-/

/-!
## Common sections for the proper-map atypical family

Use the whole base and the irreducible components of the singular
preimage as inputs. The selected points are optimal for source
defect on their respective sections. Global specialness gives
injectivity even across different inputs.
-/

namespace ZilberPink.Coordinates.RankSections

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "Var" => Subvariety B.X
local notation "S" => whole B.X

def inputs (D : Set B.X) : Set Var := insert S (maximalMembers (inside D))

def optimalPoints (T : Var) : Set B.X := {x | point x ∈ optima V.data.e (inside (T : Set B.X))}

variable {D : Set B.X}

private theorem optimal_input (hd : IsClosed D) (hn : D ≠ univ) {W : Var}
    (hw : W ∈ maximalMembers (V.data.atypical (inside D))) :
    ∃ Y ∈ inputs (B := B) D, W ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      ((W ∈ V.data.numerical ∧ Y = S) ∨ Y < S) := by
  letI := B.M.noetherian
  rcases maximalMembers_union_subset V.data.numerical (V.data.special ∩ inside D) hw with h | h
  · have he := Data.numerical_maximal_optimal (V.data_bounds B.smooth) h
    exact ⟨S, mem_insert _ _, ⟨le_whole W, fun Z _ => he.2 Z (mem_univ Z)⟩, Or.inl ⟨h.1, rfl⟩⟩
  have he := Data.inside_maximal_optimal (V.data_bounds B.smooth) (inside D) h
  obtain ⟨Y, hy, hwy⟩ := exists_maximal_inside hd he.1
  have hl : Y < S := lt_of_le_of_ne (le_whole _) (fun e => hn (univ_subset_iff.mp (fun _ hx => hy.1 (e.ge hx))))
  exact ⟨Y, mem_insert_of_mem _ hy, ⟨hwy, fun Z hz => he.2 Z (fun _ hx => hy.1 (hz hx))⟩, Or.inr hl⟩

/-- The sections have full period dimension. The input supplying a
section can be a singular-preimage component of lower orbit rank. -/
def AtypicalSections (D : Set B.X) (A F : Set Var) : Prop :=
  F.Finite ∧ (∀ T ∈ F, V.data.p T = sdim T) ∧ ∃ f : Var → B.X, InjOn f A ∧
    ∀ W ∈ A, ∃ Y ∈ inputs (B := B) D, ∃ T ∈ F, Section V Y W T (f W) ∧
      f W ∈ optimalPoints V T ∧ sdim T + V.data.p W ≤ V.data.p S ∧
      ((W ∈ V.data.numerical ∧ Y = S) ∨ sdim T + V.data.p W < V.data.p S)

theorem atypical_sections (hd : IsClosed D) (hn : D ≠ univ) :
    ∃ F, AtypicalSections V D (maximalMembers (V.data.atypical (inside D))) F := by
  letI := B.M.noetherian
  let A := maximalMembers (V.data.atypical (inside D))
  let H := inputs (B := B) D
  have hH : H.Finite := (finite_maximalMembers_inside hd).insert _
  choose F hF using fun Y : Var => sections_exist V Y
  let G := ⋃ Y ∈ H, F Y
  refine ⟨G, hH.biUnion (fun Y _ => (hF Y).1), ?_, ?_⟩
  · intro T ht
    obtain ⟨Y, _, hT⟩ := mem_iUnion₂.mp ht
    exact ((hF Y).2.1 T hT).2.2
  have hsp (Z : Var) (hz : Z ∈ A) : Z ∈ V.data.special := hz.1.elim (fun h => h.1) (fun h => h.1)
  have hex (W : Var) : ∃ x, W ∈ A → ∃ Y ∈ H, ∃ T ∈ G, Section V Y W T x ∧
      x ∈ optimalPoints V T ∧ sdim T + V.data.p W ≤ V.data.p S ∧
      ((W ∈ V.data.numerical ∧ Y = S) ∨ sdim T + V.data.p W < V.data.p S) := by
    by_cases hw : W ∈ A
    swap
    · exact ⟨Classical.arbitrary _, fun h => (hw h).elim⟩
    obtain ⟨Y, hy, ho, hh⟩ := optimal_input V hd hn hw
    obtain ⟨f, _, hf⟩ := (hF Y).2.2
    obtain ⟨T, ht, hs⟩ := hf W (relative_of_optimal ho)
    have he := hs.cut.dim
    have hr : W ∈ relative V S := (relative_whole (B := B) V).symm ▸ hsp W hw
    have hl := CodimensionTest.relative_fiber V hr.1 hr.2
    have hu := (sdim_strictMono B.smooth.1).monotone (le_whole Y)
    refine ⟨f W, fun _ => ⟨Y, hy, T, mem_iUnion₂.mpr ⟨Y, hy, ht⟩, hs, hs.optimal ho, by omega, ?_⟩⟩
    rcases hh with hh | hh
    · exact Or.inl hh
    have hk := sdim_strictMono B.smooth.1 hh
    exact Or.inr (by omega)
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  intro W hw Z hz he
  obtain ⟨_, _, _, _, hW, _⟩ := hf W hw
  obtain ⟨_, _, _, _, hZ, _⟩ := hf Z hz
  exact le_antisymm (hW.ambient Z (hsp Z hz) (he.symm ▸ hZ.cut.mem_member))
    (hZ.ambient W (hsp W hw) (he ▸ hW.cut.mem_member))

variable {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

/-- Both tests in the proper-map conjecture use this same
injection. The point heights equal the subvariety heights. -/
theorem bku_sections (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    ∃ F, AtypicalSections (B := B) V (V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg)
      (maximalMembers (BKU.atypical V hg)) F := by
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have he : BKU.atypical V hg = V.data.atypical (inside D) := by
    rw [BKU.atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq B.smooth hg hl,
      V.atypicalByDimension_eq B.smooth hg hl, Variation.chosenCombined,
      V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth B.smooth, V.pathSpecial_eq_smooth B.smooth]
    ext Z
    simp only [mem_union, mem_setOf_eq, Data.atypical, mem_inter_iff, image_subset_iff, inside, D]
  rw [he]
  have h := V.domainGeometry B.smooth hg hl
  exact atypical_sections V h.2.1 h.2.2

variable {V} {A F : Set (Subvariety B.X)}

private theorem finite_zero {T : Var} (hd : sdim T ≤ 0) : (optimalPoints V T).Finite := by
  obtain ⟨x, hx⟩ := T.isIrreducible.1
  have hl : point x ≤ T := singleton_subset_iff.mpr hx
  have he : point x = T := hl.eq_or_lt.resolve_right
    (fun h => (sdim_strictMono B.smooth.1 h).not_ge (hd.trans_eq (B.point_dim x).symm))
  exact (finite_singleton x).subset fun _ h => he.ge (h.1 rfl)

/-- No point estimate is needed on a zero-dimensional section.
This case includes a maximal atypical member equal to its input. -/
theorem AtypicalSections.finite_codimension (h : AtypicalSections V D A F) (d : ℤ)
    (hp : ∀ T ∈ F, 0 < sdim T → sdim T ≤ d → (optimalPoints V T).Finite) :
    {W ∈ A | V.data.p S ≤ V.data.p W + d}.Finite := by
  obtain ⟨hF, _, f, hi, hf⟩ := h
  let G := {T ∈ F | sdim T ≤ d}
  have hG : G.Finite := hF.subset fun _ ht => ht.1
  have hg (T) (ht : T ∈ G) : (optimalPoints V T).Finite := by
    rcases lt_or_ge 0 (sdim T) with hh | hh
    · exact hp T ht.1 hh ht.2
    exact finite_zero hh
  apply Set.Finite.of_finite_image _ (hi.mono (fun _ hw => hw.1))
  refine (hG.biUnion hg).subset ?_
  rintro _ ⟨W, ⟨hw, hd⟩, rfl⟩
  obtain ⟨_, _, T, ht, _, ho, he, _⟩ := hf W hw
  exact mem_iUnion₂.mpr ⟨T, ⟨ht, by omega⟩, ho⟩

theorem AtypicalSections.finite_positive (h : AtypicalSections V D A F)
    (hp : ∀ T ∈ F, 0 < sdim T → sdim T < V.data.p S → (optimalPoints V T).Finite) :
    {W ∈ A | 0 < V.data.p W}.Finite := by
  have hf := h.finite_codimension (V.data.p S - 1) (fun T ht hl hd => hp T ht hl (by omega))
  exact hf.subset fun W ⟨hw, hl⟩ => ⟨hw, by omega⟩

theorem AtypicalSections.finite (h : AtypicalSections V D A F)
    (hp : ∀ T ∈ F, 0 < sdim T → (optimalPoints V T).Finite) : A.Finite := by
  refine (h.finite_codimension (V.data.p S) (fun T ht hl _ => hp T ht hl)).subset ?_
  intro W hw
  have hl : 0 ≤ V.data.p W := Int.natCast_nonneg _
  exact ⟨hw, by omega⟩

/-- Numerical members with period dimension zero and no excess
source dimension in their period fiber. -/
def residual (V : Variation B.M r) : Set Var :=
  {W ∈ V.data.numerical | V.data.p W = 0 ∧ sdim W + V.data.p S = sdim S}

/-- Lower-dimensional point tests suffice also for singular-only
members and for members of excessive fiber dimension. -/
theorem AtypicalSections.finite_except (h : AtypicalSections V D A F)
    (hp : ∀ T ∈ F, 0 < sdim T → sdim T < V.data.p S → (optimalPoints V T).Finite) :
    (A \ residual V).Finite := by
  obtain ⟨hF, _, f, hi, hf⟩ := h
  let G := {T ∈ F | sdim T < V.data.p S}
  have hG : G.Finite := hF.subset fun _ ht => ht.1
  have hg (T) (ht : T ∈ G) : (optimalPoints V T).Finite := by
    rcases lt_or_ge 0 (sdim T) with hh | hh
    · exact hp T ht.1 hh ht.2
    exact finite_zero hh
  apply Set.Finite.of_finite_image _ (hi.mono diff_subset)
  refine (hG.biUnion hg).subset ?_
  rintro _ ⟨W, ⟨hw, hn⟩, rfl⟩
  obtain ⟨Y, _, T, ht, hs, ho, he, hh⟩ := hf W hw
  have hl : 0 ≤ V.data.p W := Int.natCast_nonneg _
  have hd : sdim T < V.data.p S := by
    by_contra! hk
    rcases hh with ⟨hn', heq⟩ | hlt
    · have hdim := hs.cut.dim
      rw [heq] at hdim
      exact hn ⟨hn', by omega, by omega⟩
    omega
  exact mem_iUnion₂.mpr ⟨T, ⟨ht, hd⟩, ho⟩

/-- After the lower-dimensional tests, an intrinsic height bound
is required only on the indicated numerical period-zero members. -/
theorem AtypicalSections.finite_iff_height (h : AtypicalSections V D A F)
    (hp : ∀ T ∈ F, 0 < sdim T → sdim T < V.data.p S → (optimalPoints V T).Finite) :
    A.Finite ↔ ∃ H : ℕ, ∀ W ∈ A, W ∈ residual V → V.intrinsicHeight W ≤ H := by
  constructor
  · intro hf
    obtain ⟨H, hH⟩ := (hf.image V.intrinsicHeight).bddAbove
    exact ⟨H, fun W hw _ => hH (mem_image_of_mem _ hw)⟩
  rintro ⟨H, hH⟩
  refine ((h.finite_except hp).union (V.finite_special_height B.smooth H)).subset ?_
  intro W hw
  by_cases hr : W ∈ residual V
  · exact Or.inr ⟨hr.1.1, hH W hw hr⟩
  exact Or.inl ⟨hw, hr⟩

end
end ZilberPink.Coordinates.RankSections
