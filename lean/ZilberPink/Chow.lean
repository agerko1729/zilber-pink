import ZilberPink.HeightBox
import ZilberPink.Tangents

/-!
# Counting subvarieties by bounded polynomial descriptions (§8.2)

For a fixed embedding, a point of a projective subvariety of
dimension s can be tested against all (s+1)-tuples of hyperplanes
through it using its Chow form. We define the decoding rule here. IncidenceRecovery
characterizes its image in fixed coordinates. NorthcottBound estimates
the size of coefficient descriptions given degree and height bounds.
Constructing the classical Chow form is a separate problem.
-/

namespace ZilberPink.Chow

open Set Filter Module
variable {P : Type}

/-- Coordinates on the ambient power. Off the specified set the values
are immaterial. -/
structure Presentation (P : Type) where
  /-- Number of projective coordinates. -/
  n : ℕ
  /-- Points of the ambient power in the chosen embedding. -/
  ambient : Set P
  /-- One representative of each projective point. -/
  rep : P → Fin n → ℂ
  valid : ∀ x ∈ ambient, rep x ≠ 0
  inj : ∀ x ∈ ambient, ∀ y ∈ ambient, ∀ c : ℂ, c ≠ 0 → rep x = c • rep y → x = y

variable (T : Presentation P)

/-- Intersect the recovered projective locus with the ambient space. -/
def decode (i : ℕ) (f : MvPolynomial (Fin i × Fin T.n) ℂ) : Set P :=
  {x | x ∈ T.ambient ∧ ∀ h : Fin i × Fin T.n → ℂ,
    (∀ j : Fin i, ∑ t, h (j, t) * T.rep x t = 0) → MvPolynomial.eval h f = 0}

/-- All loci admitting one bounded description. The number of hyperplanes
is at most the number of projective coordinates. -/
def bounded (k : ℕ) : Set (Set P) :=
  ⋃ i ∈ Set.Icc 1 T.n, decode T i '' HeightBox.forms (Fin i × Fin T.n) k

/-- The class fixed by the coordinates and the polynomial incidence test. -/
def described : Set (Set P) := ⋃ k, bounded T k

theorem bounded_finite (k : ℕ) : (bounded T k).Finite :=
  (Set.finite_Icc 1 T.n).biUnion (fun i _ =>
    (HeightBox.forms_finite (Fin i × Fin T.n) k).image (decode T i))

/-- An upper bound in the given cost must bound the size of a description
uniformly. The recovery and coefficient estimates must be proved separately. -/
def Controls (U : Set (Set P)) (B : Set P → ℕ) : Prop :=
  ∀ n, ∃ k, ∀ Z ∈ U ∩ described T, B Z ≤ n → Z ∈ bounded T k

theorem finite_of_cost {U : Set (Set P)} {B : Set P → ℕ} (h : Controls T U B) (n : ℕ) :
    {Z | Z ∈ U ∩ described T ∧ B Z ≤ n}.Finite := by
  obtain ⟨k, hk⟩ := h n
  exact (bounded_finite T k).subset (fun Z hZ => hk Z hZ.1 hZ.2)

/-- A linear map on the projected tangent image, in bases. Its kernel
contains the corrected independent directions from the source. -/
def Tangents (a d : Set P → ℤ) (Z L : Set P) : Prop :=
  ∃ s t u : ℕ, ∃ M : (Fin t → ℂ) →ₗ[ℂ] (Fin u → ℂ),
    ∃ v : Fin s → LinearMap.ker M, LinearIndependent ℂ v ∧
      d Z ≤ s ∧ a L ≤ finrank ℂ (LinearMap.range M) ∧ (t : ℤ) ≤ d L + a Z

theorem rank_of_tangents {a d : Set P → ℤ} {Z L : Set P} (h : Tangents a d Z L) :
    RankEstimate a d Z L := by
  obtain ⟨s, t, u, M, v, hv, hz, hr, hd⟩ := h
  apply rankEstimate_of_tangents a d Z L M s v hv hz hr
  simpa using hd

/-- Geometric comparison inputs on a fixed power. The ordinary and
finite-precision parts still require proving the comparison theorem.
The two costs are fixed functions. -/
structure Estimates (a d : Set P → ℤ) (U : Set (Set P))
    (B H : Set P → ℕ) : Prop where
  covers : ∀ Z ∈ U, Z ⊆ T.ambient
  controls : Controls T U B
  ordinary : ∀ Z ∈ optima (fun Y => a Y - d Y) U,
    ∃ L ∈ U, L ∈ described T ∧ Z ≤ L ∧ Tangents a d Z L
  estimate : ∀ Z : ℕ → Set P,
    (∀ i, Z i ∈ optima (fun Y => a Y - d Y) U ∧ Z i ∈ described T) →
    (∀ i, i + 2 ≤ B (Z i)) →
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∃ L : ℕ → Set P,
      let u := fun i => max (B (Z i)) (H (Z i))
      (∀ᶠ i in l, L i ∈ U ∧ Z i ≤ L i ∧ Tangents a d (Z i) (L i)) ∧
      Subpower l (B ∘ L) u ∧ (Subpower l (B ∘ Z) u → Subpower l (H ∘ Z) u)

variable {T} {a d : Set P → ℤ} {U : Set (Set P)} {B H : Set P → ℕ}

theorem Estimates.comparison (h : Estimates T a d U B H) :
    Comparison a d U (U ∩ described T) B where
  northcott := finite_of_cost T h.controls
  ordinary Z hZ := by
    obtain ⟨L, hL, halg, hle, ht⟩ := h.ordinary Z hZ
    exact ⟨L, hL, ⟨hL, halg⟩, hle, rank_of_tangents ht⟩
  estimate Z hZ hB := by
    obtain ⟨l, hn, htop, L, he, hsmall, hbasis⟩ := h.estimate Z (fun i => ⟨(hZ i).1, (hZ i).2.2⟩) hB
    refine ⟨l, hn, htop, L, H ∘ Z, ?_, hsmall, hbasis⟩
    exact he.mono (fun _ hi => ⟨hi.1, hi.2.1, rank_of_tangents hi.2.2⟩)

end ZilberPink.Chow
