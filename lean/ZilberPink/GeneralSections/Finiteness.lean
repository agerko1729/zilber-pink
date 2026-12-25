import ZilberPink.ASDiagonal
import ZilberPink.GeneralSections.Dimension
import ZilberPink.GeneralSections.Interpolation
import ZilberPink.GeneralSections.Pairs
import ZilberPink.GeneralSections.Pullback
import ZilberPink.GeneralSections.Triples

/-! # Very general curves and optimal finiteness -/

namespace ZilberPink.Coordinates.LinearDegree
open Set HorizontalDimension MvPolynomial
noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X} {m n : ℕ}

/-- There are only countably many special loci to avoid. A point on a
good section then has a rank witness of the specified dimension. -/
theorem generic_ranks {r : ℕ} (V : Variation B.M r)
    (s : Rows m n → Set B.X) (d : ℤ)
    (hs : ∀ T : Subvariety B.X, sdim T < d → ∃ p : Pol m n, p ≠ 0 ∧
      ∀ v, (s v ∩ (T : Set B.X)).Nonempty → eval v p = 0) :
    ∃ F : Set (Pol m n), F.Countable ∧ (∀ p ∈ F, p ≠ 0) ∧
      ∀ v, (∀ p ∈ F, eval v p ≠ 0) → ∀ z ∈ s v,
        ∃ T : Subvariety B.X, z ∈ (T : Set B.X) ∧ V.data.a T = V.pointOrbitRank z ∧ d ≤ sdim T := by
  let I := {T ∈ V.data.special | sdim T < d}
  letI := ((V.countable_special_smooth B.smooth (V.closedTransported B.smooth)).mono
    (show I ⊆ _ from fun _ h => h.1)).to_subtype
  choose p hp he using fun T : I => hs T.val T.property.2
  refine ⟨range p, countable_range _, by rintro _ ⟨i, rfl⟩; exact hp i, fun v hv z hz => ?_⟩
  obtain ⟨T, hT, h, ha⟩ := V.exists_special_above B.smooth.1 (point z)
  refine ⟨T, h rfl, (V.domain_eq_smooth B.smooth h ha.symm).symm.trans (V.domain_point z), ?_⟩
  by_contra! hdim
  let i : I := ⟨T, hT, hdim⟩
  exact hv _ (mem_range_self i) (he i v ⟨z, hz, h rfl⟩)

end
end ZilberPink.Coordinates.LinearDegree

namespace ZilberPink.Coordinates.LinearDegree

open Set MvPolynomial
open ModelConjugation.Secants (pair)
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {m : ℕ}

/-- Outside countably many proper hypersurfaces of row space, the
two-point test holds on every member of the section. -/
theorem linear_sections (hd : sdim (whole B.X) = (m : ℤ) + 1) :
    VeryGeneral fun v : Rows m B.n =>
      ∀ C ∈ inside (planes B v), FrozenOne.PairSection (B := B) W C := by
  let s (v : Rows m B.n) : Set (B.product B).X :=
    {z | z.fst ∈ planes B v ∧ z.snd ∈ planes B v ∧ z.fst ≠ z.snd}
  let V := (W.externalPair (A := B) (B := B) W).V
  have h : ∀ T : Subvariety (B.product B).X, sdim T < (2*m : ℕ) →
      ∃ p : Pol m B.n, p ≠ 0 ∧ ∀ v, (s v ∩ (T : Set (B.product B).X)).Nonempty → eval v p = 0 := by
    intro T hT
    obtain ⟨p, hp, he⟩ := pair_obstruction B hT
    exact ⟨p, hp, fun v ⟨z, a, b⟩ => he v _ a.1 _ a.2.1 a.2.2 b⟩
  obtain ⟨F, hc, hn, hv⟩ := generic_ranks (B := B.product B) V s _ h
  refine ⟨F, hc, hn, fun v he C hC u hu x hx hne => ?_⟩
  obtain ⟨T, hT, ht, hdim⟩ := hv v he (pair B u x) ⟨hC hu, hC hx, hne⟩
  exact ⟨T, hT, ht, by omega⟩

/-- Pull hyperplanes in the Segre square back along the diagonal. -/
def quadrics (B : ModelObj) {m : ℕ} (v : Rows m (B.product B).n) : Set B.X :=
  {x | pair B x x ∈ planes (B.product B) v}

/-- Interpolation at three distinct points gives a genericity test
independent of any stationary summands added later. -/
theorem quadratic_sections (hd : sdim (whole B.X) = (m : ℤ) + 1) :
    VeryGeneral fun v : Rows m (B.product B).n =>
      ∀ C ∈ inside (quadrics B v), FrozenOne.TripleSection (B := B) W C := by
  let D := (B.product B).product B
  let s (v : Rows m (B.product B).n) : Set D.X :=
    {z | z.fst.fst ∈ quadrics B v ∧ z.fst.snd ∈ quadrics B v ∧ z.snd ∈ quadrics B v ∧
      z.fst.fst ≠ z.fst.snd ∧ z.fst.fst ≠ z.snd ∧ z.fst.snd ≠ z.snd}
  let V := ((W.externalPair (A := B) (B := B) W).externalPair (A := B.product B) (B := B) W).V
  have h : ∀ T : Subvariety D.X, sdim T < (3*m : ℕ) →
      ∃ p : Pol m (B.product B).n, p ≠ 0 ∧ ∀ v, (s v ∩ (T : Set D.X)).Nonempty → eval v p = 0 := by
    intro T hT
    obtain ⟨p, hp, he⟩ := triple_obstruction B hT
    refine ⟨p, hp, fun v hv => ?_⟩
    obtain ⟨z, ⟨a, b, c, hab, hac, hbc⟩, ht⟩ := hv
    exact he v _ _ _ ht hab hac hbc a b c
  obtain ⟨F, hc, hn, hv⟩ := generic_ranks (B := D) V s _ h
  refine ⟨F, hc, hn, fun v he C hC u hu x hx y hy e₁ e₂ e₃ => ?_⟩
  obtain ⟨T, hT, ht, hdim⟩ := hv v he ⟨pair B u x, y⟩ ⟨hC hu, hC hx, hC hy, e₁, e₂, e₃⟩
  exact ⟨T, hT, ht, by omega⟩

theorem linear_curves (hd : sdim (whole B.X) = (m : ℤ) + 1)
    {U : Set B.X} (ho : IsOpen U) (hn : U.Nonempty) :
    VeryGeneral fun v : Rows m B.n => CurveSection B (planes B v) ∧
      ∀ C ∈ maximalMembers (inside (planes B v)),
        ((C : Set B.X) ∩ U).Nonempty ∧ FrozenOne.PairSection (B := B) W C := by
  have h := very_general_pure_sections (d := 1) (B := B) (D := B) B.M.regular_id B.M.regular_id
    (fun _ => rfl) hd ho hn
  exact (h.both (linear_sections (B := B) W hd)).mono fun _ ⟨⟨hc, hu⟩, hv⟩ =>
    ⟨hc, fun C hC => ⟨hu C hC, hv C hC.1⟩⟩

theorem quadratic_curves (hd : sdim (whole B.X) = (m : ℤ) + 1) :
    VeryGeneral fun v : Rows m (B.product B).n => CurveSection B (quadrics B v) ∧
      ∀ C ∈ maximalMembers (inside (quadrics B v)), FrozenOne.TripleSection (B := B) W C := by
  have h := very_general_pure_sections (d := 1) (B := B) (D := B.product B) B.M.regular_diagonal
    (B.M.regular_fst B.M) (fun _ => rfl) hd isOpen_univ univ_nonempty
  exact (h.both (quadratic_sections (B := B) W hd)).mono fun _ ⟨⟨hc, _⟩, hv⟩ =>
    ⟨hc, fun C hC => hv C hC.1⟩

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Finiteness on very general curves

The conditions in coefficient space are independent of the choice
of a stationary summand. The rank bounds measure
dimensions of orbits of Hodge flags.
-/

namespace ZilberPink.Coordinates.LinearDegree

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {m : ℕ}
local notation "E" => whole B.X

/-- Linear sections suffice when the monodromy detectors have
positive period dimension on the large members meeting one open. -/
theorem linear_detected (hd : sdim E = (m : ℤ) + 1)
    {P : Subvariety B.X → Prop} {z : B.X} (hP : W.V.DetectsMonodromy (B := B) z P)
    {U : Set B.X} (ho : IsOpen U) (hn : U.Nonempty)
    (hp : ∀ Y, sdim E - 2 ≤ sdim Y → ((Y : Set B.X) ∩ U).Nonempty → P Y) :
    VeryGeneral fun v : Rows m B.n => FiniteSection (B := B) W (planes B v) := by
  apply (linear_curves (B := B) W hd ho hn).mono
  rintro v ⟨hv, hs⟩
  refine ⟨hv, fun C hC => ?_⟩
  obtain ⟨hu, ht⟩ := hs C hC
  exact ht.finite_on_open (hv.2.2 C hC) ho hu hP hp

theorem linear_simple (hd : sdim E = (m : ℤ) + 1)
    {z : B.X} (hi : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
    (hp : 3 ≤ W.V.data.p E) :
    VeryGeneral fun v : Rows m B.n => FiniteSection (B := B) W (planes B v) := by
  obtain ⟨U, ho, hn, hu⟩ := W.V.exists_open_fiber_bound B.smooth
  refine linear_detected (B := B) W hd (W.V.simple_detects hi) ho hn fun Y hY hy => ?_
  have := hu Y hy
  omega

/-- Quadrics suffice as soon as only finitely many divisors lose
at least two dimensions of the monodromy orbit. -/
theorem quadratic_of_divisors (hd : sdim E = (m : ℤ) + 1)
    (hm : {Y : Subvariety B.X | sdim E - 1 ≤ sdim Y ∧
      W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1}.Finite) :
    VeryGeneral fun v : Rows m (B.product B).n => FiniteSection (B := B) W (quadrics B v) := by
  exact (quadratic_curves (B := B) W hd).mono fun _ ⟨h, hs⟩ =>
    ⟨h, fun C hC => (hs C hC).finite_of_divisors (h.2.2 C hC).le hm⟩

theorem quadratic_simple (hd : sdim E = (m : ℤ) + 1)
    {z : B.X} (hi : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
    (hp : 2 ≤ W.V.data.p E) :
    VeryGeneral fun v : Rows m (B.product B).n => FiniteSection (B := B) W (quadrics B v) := by
  exact (quadratic_curves (B := B) W hd).mono fun _ ⟨h, hs⟩ =>
    ⟨h, fun C hC => (hs C hC).simple (h.2.2 C hC).le hi hp⟩

theorem quadratic_full_moving (hd : sdim E = (m : ℤ) + 1)
    (hp : W.V.restrictedMonodromyRank E = W.V.data.p E) :
    VeryGeneral fun v : Rows m (B.product B).n => FiniteSection (B := B) W (quadrics B v) := by
  exact (quadratic_curves (B := B) W hd).mono fun _ ⟨h, hs⟩ =>
    ⟨h, fun C hC => (hs C hC).of_full_moving (h.2.2 C hC).le hp.le⟩

end
end ZilberPink.Coordinates.LinearDegree
