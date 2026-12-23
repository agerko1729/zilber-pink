import ZilberPink.Slicing.Lines
import ZilberPink.Slicing.Atypical

/-!
# Finiteness of divisors under a dominant parametrization

## Lifting subvarieties under a dominant regular map
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section
variable {A B : ModelObj} {f : A.X → B.X}

/-- Every subvariety meeting a fixed nonempty open of the target is dominated
by a source subvariety of the same codimension. -/
theorem ProjectiveModel.RegularInCharts.exists_open_lifting
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧ ∀ Z : Subvariety B.X,
      ((Z : Set B.X) ∩ U).Nonempty → ∃ W : Subvariety A.X, hf.imageClosure W = Z ∧
        sdim (whole A.X) - sdim W = sdim (whole B.X) - sdim Z := by
  have he := hf.imageClosure_whole hd
  obtain ⟨E, hE, heE, hl⟩ := hf.exists_large_inverse_image (whole A.X)
  obtain ⟨F, hF, heF, hu⟩ := hf.generic_relative_dim (whole A.X)
  rw [he] at hl hu
  let D := Eᶜ ∩ Fᶜ
  have hD : IsOpen D := hE.isOpen_compl.inter hF.isOpen_compl
  obtain ⟨t, _, ht⟩ := (whole A.X).isIrreducible.2 _ _ hE.isOpen_compl hF.isOpen_compl
    (not_subset.mp heE.not_ge) (not_subset.mp heF)
  letI := A.irreducible_openPart hD ⟨t, ht⟩
  have hi : DenseRange (Subtype.val : D → A.X) := by
    rw [DenseRange, Subtype.range_val]
    exact ModelObj.dense_open hD ⟨t, ht⟩
  let hg := hf.comp (A.M.sameCoordinates_restrictOpen hD).regular
  obtain ⟨U, hU, hn, him⟩ := hg.exists_open_in_image (whole ↥D)
  rw [hg.imageClosure_whole (hd.comp hi hf.continuous)] at him
  refine ⟨U, hU, hn.mono inter_subset_right, ?_⟩
  rintro Z ⟨y, hy, hyU⟩
  obtain ⟨x, _, rfl⟩ := him ⟨mem_univ _, hyU⟩
  letI := A.M.t1
  have hp : hf.imageClosure (ZilberPink.point x.val) ≤ Z :=
    closure_minimal (image_subset_iff.mpr (singleton_subset_iff.mpr hy)) Z.isClosed
  obtain ⟨W, hx, hW, hz, hlow⟩ := hl (ZilberPink.point x.val) Z (le_whole _)
    (fun h => x.property.1 (h rfl)) hp (le_whole Z)
  have hupp := hu W hW (fun h => x.property.2 (h (hx rfl)))
  have hh : hf.imageClosure W = Z := hz.eq_or_lt.resolve_right fun hlt => by
    have := sdim_strictMono B.smooth.1 hlt
    omega
  rw [hh] at hupp
  exact ⟨W, hh, by omega⟩

/-- Divisors missing the lifting open are maximal in its closed complement.
The two orbit dimensions are preserved for the remaining divisors. -/
theorem Variation.finite_double_divisors_of_dense {r : ℕ} (V : Variation B.M r)
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f)
    (h : (Slicing.lossTwo (B := A) (V.pullback hf)).Finite) :
    (Slicing.lossTwo (B := B) V).Finite := by
  obtain ⟨U, ho, ⟨y, hy⟩, hl⟩ := hf.exists_open_lifting hd
  have hn : Uᶜ ≠ univ := fun h' => (show y ∈ Uᶜ from h'.symm ▸ mem_univ y) hy
  refine ((BKU.finite_in_closed B ho.isClosed_compl hn).union (h.image hf.imageClosure)).subset ?_
  rintro Z ⟨hz, hr⟩
  by_cases hZ : (Z : Set B.X) ⊆ Uᶜ
  · exact Or.inl ⟨hZ, hz.ge⟩
  obtain ⟨t, ht, ht'⟩ := not_subset.mp hZ
  obtain ⟨W, hW, hw⟩ := hl Z ⟨t, ht, not_not.mp ht'⟩
  refine Or.inr ⟨W, ⟨by omega, ?_⟩, hW⟩
  rwa [(V.pullback_ranks hf B.smooth _).2, (V.pullback_ranks hf B.smooth _).2,
    hW, hf.imageClosure_whole hd]

end
end ZilberPink.Coordinates

/-!
## Atypical divisors on unirational bases

At a domain level with proper period map, finiteness on punctured
lines implies finiteness of atypical divisors on unirational bases. If the
period dimension is at most two and there are finitely many
atypical divisors, only the maximal period-zero members of
source codimension two still need a height bound.
-/

namespace ZilberPink.Coordinates

open Set Slicing AffinePrincipal DomainQuotient
noncomputable section

variable {B : ModelObj} {r d : ℕ} {q : PrimeChart.Pol d} {hq : q ≠ 0}
    {φ : (obj q hq).X → B.X}

theorem Variation.FiniteOnLines.unirational_divisors {V : Variation B.M r}
    (h : Variation.FiniteOnLines (S := B) V)
    (hφ : (obj q hq).M.RegularInCharts B.M φ) (hs : DenseRange φ) :
    (lossTwo (B := B) V).Finite :=
  V.finite_double_divisors_of_dense (A := obj q hq) hφ hs
    (h.pullback (A := obj q hq) hφ).principal_divisors

namespace BKU

variable (V : Variation B.M r) {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
local notation "Y" => whole B.X

include hl hp in
theorem unirational_divisors (hφ : (obj q hq).M.RegularInCharts B.M φ) (hs : DenseRange φ)
    (h : Variation.FiniteOnLines (S := B) V) : (atypicalDivisors (B := B) V hg).Finite :=
  finite_atypical_divisors V hg hl hp (h.unirational_divisors hφ hs)

include hl hp in
/-- Every atypical member of period codimension one is a source divisor. -/
theorem divisor_of_period_codimension_one {Z : Subvariety B.X}
    (h : Z ∈ atypical V hg) (hd : V.data.p Y ≤ V.data.p Z + 1) :
    Z ∈ atypicalDivisors (B := B) V hg := by
  obtain ⟨hs, hlt⟩ := (OrbitLoss.atypical_bounds V hg hl hp).2 h
  have hf := (V.inequalities_of_closed B.smooth (V.closedTransported B.smooth) hs hlt.le).1
  have ht := sdim_strictMono B.smooth.1 hlt
  exact ⟨show sdim Z + 1 = sdim Y by omega, h⟩

include hl hp

/-- All positive-period atypical members, without a maximality restriction. -/
theorem finite_positive_period_two (hd : V.data.p (whole B.X) ≤ 2)
    (hf : (atypicalDivisors (B := B) V hg).Finite) :
    {Z ∈ atypical V hg | 0 < V.data.p Z}.Finite :=
  hf.subset fun _ hz => divisor_of_period_codimension_one V hg hl hp hz.1 (by have := hz.2; omega)

/-- The bound is needed only for maximal members of period dimension
zero and codimension two in the source. -/
theorem period_two_iff_height (hd : V.data.p (whole B.X) ≤ 2)
    (hf : (atypicalDivisors (B := B) V hg).Finite) :
    ((maximalMembers (atypical V hg)).Finite ∧ locus (atypical V hg) ≠ univ) ↔
    ∃ H : ℕ, ∀ Z ∈ maximalMembers (atypical V hg),
      V.data.p Z = 0 → sdim Z + 2 = sdim Y → V.intrinsicHeight Z ≤ H := by
  constructor
  · rintro ⟨hm, _⟩
    obtain ⟨H, hH⟩ := (hm.image V.intrinsicHeight).bddAbove
    exact ⟨H, fun Z hz _ _ => hH (mem_image_of_mem _ hz)⟩
  rintro ⟨H, hH⟩
  constructor
  · refine (hf.union (V.finite_special_height B.smooth H)).subset ?_
    intro Z hZ
    obtain ⟨hs, hlt⟩ := (OrbitLoss.atypical_bounds V hg hl hp).2 hZ.1
    by_cases h : sdim Z + 1 = sdim Y
    · exact .inl ⟨h, hZ.1⟩
    have hu := (V.inequalities_of_closed B.smooth (V.closedTransported B.smooth) hs hlt.le).1
    have ht := sdim_strictMono B.smooth.1 hlt
    have hn : 0 ≤ V.data.p Z := Int.natCast_nonneg _
    exact .inr ⟨hs, hH Z hZ (by omega) (by omega)⟩
  rw [atypical_eq V hg B.smooth hl hp]
  exact V.atypicalBySheaf_ne_univ (B := B) hg hl

end BKU
end
end ZilberPink.Coordinates
