import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Nat.Find
import ZilberPink.Hodge

/-!
# Generic dimensions from point groups and holomorphic plots

The rational equations cut out complex points in GL. The point group
contains the full Hodge torus (including the weight). We count tangent
directions modulo the parabolic stabilizing the whole flag. On smooth bases,
`very_general_group` and `domain_realOrbit_of_max_group_smooth`
compare the maximum with the generic orbit dimension. For the
dimension of the period image at a proper level see `BKUImages`.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
variable {r : ℕ}

/-- Complex points of a rational algebraic subgroup of GL.
Denominators that are powers of the determinant can be cleared. -/
structure RationalGroup (S : Set (Mat r)) : Prop where
  equations : ∃ E : Set (MvPolynomial (Fin r × Fin r) ℚ),
    S = {g | g.det ≠ 0 ∧ ∀ f ∈ E, MvPolynomial.eval₂ (algebraMap ℚ ℂ)
      (fun ij => g ij.1 ij.2) f = 0}
  one_mem : 1 ∈ S
  mul_mem : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  inverse_mem : ∀ g ∈ S, ∃ h ∈ S, g * h = 1 ∧ h * g = 1

/-- The real points of the Deligne torus act by these characters
on the splitting columns. -/
def hodgeTorus (w : ℤ) (label : Fin r → ℤ) (B : Mat r) : Set (Mat r) :=
  {g | ∃ z : ℂ, z ≠ 0 ∧ ∀ i j,
    (g * B) i j = B i j * z ^ label j * (star z) ^ (w - label j)}

/-- Intersection of all rational algebraic subgroups containing the torus. -/
def pointGroup (w : ℤ) (label : Fin r → ℤ) (B : Mat r) : Set (Mat r) :=
  {g | ∀ S, RationalGroup S → hodgeTorus w label B ⊆ S → g ∈ S}

/-- Tangents of holomorphic arcs through the identity. -/
def lie (S : Set (Mat r)) : Set (Mat r) :=
  {v | ∃ f : ℂ → Mat r, f 0 = 1 ∧ (∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ S) ∧
    ∀ i j, AnalyticAt ℂ (fun z => f z i j) 0 ∧ deriv (fun z => f z i j) 0 = v i j}

/-- Lie algebra of the flag stabilizer. -/
def parabolic (label : Fin r → ℤ) (B : Mat r) : Set (Mat r) :=
  {T | ∀ p, ∀ v ∈ step label B p, T.mulVec v ∈ step label B p}

/-- At least k independent directions in S modulo P. -/
def independentMod (k : ℕ) (S P : Set (Mat r)) : Prop :=
  ∃ T : Fin k → Mat r, (∀ i, T i ∈ S) ∧
    ∀ c : Vec k, (∑ i, c i • T i) ∈ P → c = 0

/-- Largest successful rank test, with zero as fallback. -/
noncomputable def maxRank (r : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact Nat.findGreatest P (r * r)

theorem maxRank_mono {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) :
    maxRank r P ≤ maxRank r Q := by
  classical
  exact Nat.findGreatest_mono_left h _

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r)

/-- Detect independent Lie directions somewhere on the input. -/
def groupTest (Z : Set X) (k : ℕ) : Prop :=
  ∃ x ∈ Z, independentMod k (lie (pointGroup V.weight V.label (V.H x x))) {0}

/-- Detect independent directions of the full orbit of the filtration. -/
def domainTest (Z : Set X) (k : ℕ) : Prop :=
  ∃ x ∈ Z, independentMod k (lie (pointGroup V.weight V.label (V.H x x)))
    (parabolic V.label (V.H x x))

/-- An immersed period image of a holomorphic plot in Z. A tangent in
the kernel takes each column into its original filtration step. -/
def periodTest (Z : Set X) (k : ℕ) : Prop :=
  ∃ (i : X) (f : Vec k → X) (B : Vec k → Mat r), M.Plot f ∧
    (∀ᶠ t in 𝓝 (0 : Vec k), f t ∈ V.patch i ∧ f t ∈ Z) ∧
    HorizontalFrame V.label (V.H i ∘ f) B ∧
    ∀ v, (∀ j, (fun u => tangent B v u j) ∈ step V.label (B 0) (V.label j)) → v = 0

variable [IrreducibleSpace X]

/-- Data for the numerical problem on the original base. The group
dimension serves as a group label only for nested subvarieties. -/
noncomputable def data : Data (Subvariety X) ℕ where
  base := whole X
  dim := sdim
  a Z := maxRank r (V.domainTest (Z : Set X))
  p Z := maxRank r (V.periodTest (Z : Set X))
  g Z := maxRank r (V.groupTest (Z : Set X))

theorem group_mono : Monotone V.data.g := by
  intro Z Y h
  apply maxRank_mono
  rintro k ⟨x, hx, hr⟩
  exact ⟨x, h hx, hr⟩

theorem domain_mono : Monotone V.data.a := by
  intro Z Y h
  apply Int.ofNat_le.mpr
  apply maxRank_mono
  rintro k ⟨x, hx, hr⟩
  exact ⟨x, h hx, hr⟩

theorem period_mono : Monotone V.data.p := by
  intro Z Y h
  apply Int.ofNat_le.mpr
  apply maxRank_mono
  rintro k ⟨i, f, B, hf, hp, hb, hi⟩
  exact ⟨i, f, B, hf, hp.mono (fun _ ht => ⟨ht.1, h ht.2⟩), hb, hi⟩

end Variation
end ZilberPink.Coordinates
