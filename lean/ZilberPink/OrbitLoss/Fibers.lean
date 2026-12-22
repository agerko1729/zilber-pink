import ZilberPink.OrbitLoss.Defect
import ZilberPink.OrbitLoss.Separation

/-!
# Period fibers and the full strict drop locus

A bound on the dimension of subvarieties contracted by the period map
bounds the difference between source and period dimensions on every input.
When no fiber exceeds the generic fiber dimension, a strict source-defect
drop implies a strict period-defect drop.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "S" => whole B.X

def properSpecial : Set (Subvariety B.X) := {Z ∈ V.data.special | Z < S}

theorem strictDrops_eq_locus : strictDrops (B := B) V = locus (properSpecial (B := B) V) := by
  ext x
  constructor
  · intro hx
    obtain ⟨Z, hs, hp, he⟩ := V.exists_special_above B.smooth.1 (point x)
    have hj := (V.domain_point x).symm.trans (V.domain_eq_smooth B.smooth hp he.symm)
    exact mem_iUnion₂.mpr ⟨Z, ⟨hs, lt_of_le_of_ne (le_whole Z) (by
      rintro rfl
      exact hj.not_lt hx)⟩, hp rfl⟩
  intro hx
  obtain ⟨Z, ⟨hs, ht⟩, hx⟩ := mem_iUnion₂.mp hx
  exact ((V.domain_isGreatest Z).2 ⟨x, hx, rfl⟩).trans_lt (V.domain_lt_of_special_smooth B.smooth hs ht)

theorem closed_strictDrops_iff :
    IsClosed (strictDrops (B := B) V) ↔ (maximalMembers (properSpecial (B := B) V)).Finite := by
  rw [strictDrops_eq_locus]
  have hc : (properSpecial (B := B) V).Countable :=
    (V.countable_special_smooth B.smooth (V.closedTransported B.smooth)).mono (fun _ h => h.1)
  exact (closed_locus_iff_finite B hc).trans (finiteUnion_iff_maximal B.smooth.1)

variable {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

theorem atypical_bounds (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    V.data.numerical ⊆ BKU.atypical V hg ∧ BKU.atypical V hg ⊆ properSpecial (B := B) V := by
  rw [BKU.atypical_eq V hg B.smooth hl hp]
  constructor
  · rw [V.atypicalBySheaf_eq, V.atypicalByDimension_eq B.smooth hg hl, Variation.chosenCombined,
      V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth B.smooth]
    exact subset_union_left
  intro Z hZ
  refine ⟨(V.pathSpecial_eq_smooth B.smooth).subset hZ.1, lt_of_le_of_ne (le_whole Z) ?_⟩
  rintro rfl
  exact V.atypicalBySheaf_ne_univ (B := B) hg hl (univ_subset_iff.mp
    (fun x _ => mem_iUnion₂.mpr ⟨S, hZ, mem_univ x⟩))

/-- Dimension bound on all irreducible closed algebraic subvarieties
contained in an individual fiber. The fibers need not be assumed closed. -/
def PeriodFibersLE (k : ℤ) : Prop :=
  ∀ t (Z : Subvariety B.X), (Z : Set B.X) ⊆ (V.hodgePeriodMap hg B.smooth ∘ B.M.point) ⁻¹' {t} → sdim Z ≤ k

theorem periodFibersLE_iff {k : ℤ} :
    PeriodFibersLE (B := B) V hg k ↔ ∀ Z, sdim Z - V.data.p Z ≤ k := by
  constructor
  · intro h Z
    obtain ⟨x, hx⟩ := Z.isIrreducible.1
    obtain ⟨T, _, ht, hz, hd⟩ := V.exists_large_contracted (B := B) hx
    apply hd.trans (h (V.hodgePeriodMap hg B.smooth (B.M.point x)) T ?_)
    exact fun y hy => (V.hodgePeriodMap_eq_iff B.smooth hg y x).mpr
      (V.chosenPeriodMap_constant_on hg B.smooth hz hy ht)
  intro h t Z ht
  have hz : V.data.p Z = 0 := V.period_eq_zero_of_chosenPeriodMap_constant hg fun x hx y hy =>
    (V.hodgePeriodMap_eq_iff B.smooth hg x y).mp ((ht hx).trans (ht hy).symm)
  simpa only [hz, sub_zero] using h Z

/-- Finite fibers at any level containing monodromy give equality
of period and source dimension even on singular subvarieties. -/
theorem period_eq_sdim_of_finite_fibers
    (hf : ∀ t, (V.hodgePeriodMap hg B.smooth ⁻¹' {t}).Finite) (Z : Subvariety B.X) :
    V.data.p Z = sdim Z := by
  have h : PeriodFibersLE (B := B) V hg 0 := by
    intro t T ht
    have hc := ((hf t).image (fun u => point (B.M.value u))).countable
    obtain ⟨_, ⟨u, _, rfl⟩, hu⟩ := covered_by_one B hc (Y := T) fun x hx =>
      mem_iUnion₂.mpr ⟨point x, ⟨B.M.point x, ht hx, rfl⟩, rfl⟩
    exact ((sdim_strictMono B.smooth.1).monotone hu).trans_eq (B.point_dim _)
  exact le_antisymm (V.period_le_sdim Z) (sub_nonpos.mp ((periodFibersLE_iff V hg).mp h Z))

variable (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (he : ∀ Z ∈ properSpecial (B := B) V, V.data.e Z < V.data.e (whole B.X))
    (hf : PeriodFibersLE (B := B) V hg (sdim (whole B.X) - V.data.p (whole B.X)))

include hf in
theorem period_codim_le (Z : Subvariety B.X) :
    V.data.p S - V.data.p Z ≤ sdim S - sdim Z := by
  have h := (periodFibersLE_iff V hg).mp hf Z
  omega

include hl hp he hf

theorem atypical_eq_properSpecial : BKU.atypical V hg = properSpecial (B := B) V := by
  obtain ⟨hn, hs⟩ := atypical_bounds (B := B) V hg hl hp
  refine Subset.antisymm hs fun Z hZ => hn ⟨hZ.1, ?_⟩
  change V.data.a Z - V.data.p Z < V.data.a S - V.data.p S
  have hd := he Z hZ
  simp only [Variation.source_defect_sdim] at hd
  have hc := period_codim_le V hg hf Z
  omega

theorem finite_atypical_iff_closed :
    (maximalMembers (BKU.atypical V hg)).Finite ↔ IsClosed (strictDrops (B := B) V) := by
  rw [atypical_eq_properSpecial V hg hl hp he hf, closed_strictDrops_iff]

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Contracted divisors in period dimension at most two

A strict decrease of source defect can fail to decrease period
defect only on a contracted divisor when the period dimension is
at most two. There are finitely many such divisors. None contains
a smaller special subvariety. Thus, if all maximal proper specials
have smaller source defect, keeping or omitting exceptional divisors
via the singular-image clause does not affect finiteness.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "Y" => whole B.X

/-- Source and period defects can disagree this way only at an
orbit loss of exactly two, on a divisor of period dimension zero. -/
theorem contracted_divisor (hp : V.data.p Y ≤ 2) {Z : Subvariety B.X}
    (he : V.data.e Z < V.data.e Y) (hd : V.data.δ Y ≤ V.data.δ Z) :
    V.data.p Y = 2 ∧ V.data.p Z = 0 ∧ sdim Z + 1 = sdim Y ∧ V.data.a Z + 2 = V.data.a Y := by
  have hz := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Z) (ne_of_apply_ne _ he.ne))
  have hn : 0 ≤ V.data.p Z := Int.natCast_nonneg _
  simp only [Variation.source_defect_sdim] at he
  unfold Data.δ at hd
  omega

/-- The exception set is finite even without specialness. -/
theorem finite_source_exceptions (hp : V.data.p Y ≤ 2) :
    {Z | V.data.e Z < V.data.e Y ∧ V.data.δ Y ≤ V.data.δ Z}.Finite := by
  letI := B.M.noetherian
  obtain ⟨U, ho, ⟨x, hx⟩, hb⟩ := V.exists_open_fiber_bound B.smooth
  refine (finite_maximalMembers_inside ho.isClosed_compl).subset ?_
  rintro Z ⟨he, hd⟩
  obtain ⟨hy, hz, hdim, _⟩ := contracted_divisor V hp he hd
  refine ⟨fun t ht hu => ?_, fun W hw hlt => ?_⟩
  · have hf := hb Z ⟨t, ht, hu⟩
    omega
  have hw' : W < Y := lt_of_le_of_ne (le_whole W) (fun h => hw (h.symm ▸ mem_univ x) hx)
  have h₁ := sdim_strictMono B.smooth.1 hlt
  have h₂ := sdim_strictMono B.smooth.1 hw'
  omega

theorem finite_nonnumerical (hp : V.data.p Y ≤ 2)
    (he : ∀ Z ∈ properSpecial (B := B) V, V.data.e Z < V.data.e Y) :
    (properSpecial (B := B) V \ V.data.numerical).Finite :=
  (finite_source_exceptions V hp).subset fun Z hz =>
    ⟨he Z hz.1, le_of_not_gt fun h => hz.2 ⟨hz.1.1, h⟩⟩

/-- This includes any choice of the additional proper specials
selected by a singular-image condition. -/
theorem maximal_eq_inter (hp : V.data.p Y ≤ 2)
    (he : ∀ Z ∈ maximalMembers (properSpecial (B := B) V), V.data.e Z < V.data.e Y)
    {A : Set (Subvariety B.X)} (hl : V.data.numerical ⊆ A) (hu : A ⊆ properSpecial (B := B) V) :
    maximalMembers A = maximalMembers (properSpecial (B := B) V) ∩ A := by
  ext Z
  constructor
  · rintro ⟨hz, hm⟩
    have hs := hu hz
    have inc := sdim_strictMono B.smooth.1
    obtain ⟨T, ht, hzt⟩ := exists_maximal_above sdim (properSpecial (B := B) V) (sdim Y)
      (fun _ h => (inc h.2).le) (fun _ _ _ _ h => inc h) hs
    rcases hzt.eq_or_lt with rfl | hlt
    · exact ⟨ht, hz⟩
    have hd : V.data.δ Y ≤ V.data.δ T :=
      le_of_not_gt fun h => hm T (hl ⟨ht.1.1, h⟩) hlt
    have h₀ := (contracted_divisor V hp (he T ht) hd).2.1
    exact (hs.1 T hlt (V.group_eq_of_period_zero_smooth B.smooth h₀ hlt.le).symm).elim
  rintro ⟨hm, hz⟩
  exact ⟨hz, fun T ht => hm.2 T (hu ht)⟩

/-- No bound on individual period fibers is required. A strict
source inequality on the maximal proper specials suffices. -/
theorem closed_iff_maximal_surface (hp : V.data.p Y ≤ 2)
    (he : ∀ Z ∈ maximalMembers (properSpecial (B := B) V), V.data.e Z < V.data.e Y)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hf : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    IsClosed (strictDrops (B := B) V) ↔ (maximalMembers (BKU.atypical V hg)).Finite := by
  obtain ⟨hn, hs⟩ := atypical_bounds (B := B) V hg hl hf
  rw [closed_strictDrops_iff, maximal_eq_inter V hp he hn hs]
  refine ⟨fun h => h.subset inter_subset_left, fun h =>
    (h.union (finite_source_exceptions V hp)).subset fun Z hz => ?_⟩
  rcases lt_or_ge (V.data.δ Z) (V.data.δ Y) with hd | hd
  · exact Or.inl ⟨hz, hn ⟨hz.1.1, hd⟩⟩
  exact Or.inr ⟨he Z hz, hd⟩

end
end ZilberPink.Coordinates.OrbitLoss
