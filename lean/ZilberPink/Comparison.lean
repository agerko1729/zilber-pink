import Mathlib.Order.Filter.AtTopBot.Basic
import ZilberPink.Order

/-!
# The last size contradiction in §8.2

The properties in `Comparison` are mathematical hypotheses. In the
manuscript they require a graph representative, tangent estimates,
algebraicity of the Hodge locus, and both parts of EZP Theorem 7.6.
The filter allows passing to a subsequence or a nonprincipal ultrafilter.
-/

namespace ZilberPink

open Filter
variable {α : Type*} [PartialOrder α]

/-- A subpower bound on nonnegative integer costs, expressed without logs. -/
def Subpower (l : Filter ℕ) (b u : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ i in l, b i ^ k ≤ u i

/-- The rank inequality for the tangent comparison over a larger locus.
In the application `d` counts source dimensions and `a` flag directions. -/
def RankEstimate (a d : α → ℤ) (Z L : α) : Prop :=
  a L + d Z ≤ d L + a Z

theorem eq_of_rank_estimate {a d : α → ℤ} {U : Set α} {Z L : α}
    (hz : Optimal (fun Y => a Y - d Y) U Z) (hl : L ∈ U)
    (hle : Z ≤ L) (hr : RankEstimate a d Z L) : Z = L := by
  by_contra hne
  have hd : a Z - d Z < a L - d L := hz.2 L hl (lt_of_le_of_ne hle hne)
  unfold RankEstimate at hr
  omega

/-- Inputs for the size argument. `alg` labels loci defined over the
algebraic numbers. `B` measures their Chow complexity. The thresholds
are allowed to depend on the whole sequence. -/
structure Comparison (a d : α → ℤ) (U alg : Set α) (B : α → ℕ) : Prop where
  northcott : ∀ n, {Z | Z ∈ alg ∧ B Z ≤ n}.Finite
  ordinary : ∀ Z ∈ optima (fun Y => a Y - d Y) U,
    ∃ L ∈ U, L ∈ alg ∧ Z ≤ L ∧ RankEstimate a d Z L
  estimate : ∀ Z : ℕ → α, (∀ i, Z i ∈ optima (fun Y => a Y - d Y) U ∧ Z i ∈ alg) →
    (∀ i, i + 2 ≤ B (Z i)) →
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∃ (L : ℕ → α) (H : ℕ → ℕ),
      let u := fun i => max (B (Z i)) (H i)
      (∀ᶠ i in l, L i ∈ U ∧ Z i ≤ L i ∧ RankEstimate a d (Z i) (L i)) ∧
      Subpower l (B ∘ L) u ∧ (Subpower l (B ∘ Z) u → Subpower l H u)

namespace Comparison

variable {a d : α → ℤ} {U alg : Set α} {B : α → ℕ} (h : Comparison a d U alg B)
include h

theorem algebraic : optima (fun Y => a Y - d Y) U ⊆ alg := by
  intro Z hZ
  obtain ⟨L, hL, halg, hle, hr⟩ := h.ordinary Z hZ
  rwa [eq_of_rank_estimate hZ hL hle hr]

/-- First descend each optimum. Only after applying optimality again at
finite precision can the small-basis estimate be used at the original
marking. No assertion about nonoptimal loci is needed. -/
theorem finite : (optima (fun Y => a Y - d Y) U).Finite := by
  classical
  by_contra hinf
  have high : ∀ i : ℕ, ∃ Z ∈ optima (fun Y => a Y - d Y) U, i + 2 ≤ B Z := by
    intro i
    by_contra! hh
    apply hinf
    exact (h.northcott (i + 2)).subset (fun Z hZ => ⟨h.algebraic hZ, (hh Z hZ).le⟩)
  choose Z hopt hhigh using high
  obtain ⟨l, hn, _, L, H, he, hsmall, hbasis⟩ :=
    h.estimate Z (fun i => ⟨hopt i, h.algebraic (hopt i)⟩) hhigh
  letI : l.NeBot := hn
  have heq : ∀ᶠ i in l, Z i = L i := he.mono
    (fun i hi => eq_of_rank_estimate (hopt i) hi.1 hi.2.1 hi.2.2)
  have hz : Subpower l (B ∘ Z) (fun i => max (B (Z i)) (H i)) := by
    intro k
    refine (heq.and (hsmall k)).mono ?_
    rintro i ⟨hi, hle⟩
    exact (congrArg (fun Y => B Y ^ k) hi).le.trans hle
  obtain ⟨i, hb, hh⟩ := ((hz 2).and (hbasis hz 2)).exists
  let u := max (B (Z i)) (H i)
  have hu : 2 ≤ u := le_trans (by have := hhigh i; omega : 2 ≤ B (Z i)) (le_max_left ..)
  change B (Z i) ^ 2 ≤ u at hb
  change H i ^ 2 ≤ u at hh
  have hsq : u ^ 2 ≤ u := by
    rcases le_total (B (Z i)) (H i) with hle | hle
    · have hu' : u = H i := max_eq_right hle
      rw [← hu'] at hh
      exact hh
    · have hu' : u = B (Z i) := max_eq_left hle
      rw [← hu'] at hb
      exact hb
  have hdouble := Nat.mul_le_mul_right u hu
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hsq
  omega

end Comparison

/-- Allowing the algebraic class and the cost to vary without restrictions
would only rephrase the finiteness problem. The main reduction fixes the
class by polynomial incidence and requires a bound on descriptions. -/
theorem exists_comparison_iff_finite (a d : α → ℤ) (U : Set α) :
    (∃ (alg : Set α) (B : α → ℕ), Comparison a d U alg B) ↔
      (optima (fun Y => a Y - d Y) U).Finite := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h.finite
  · intro hf
    refine ⟨optima (fun Y => a Y - d Y) U, fun _ => 0, ?_, ?_, ?_⟩
    · exact fun _ => hf.subset (fun _ h => h.1)
    · intro Z hZ
      refine ⟨Z, hZ.1, hZ, le_rfl, ?_⟩
      unfold RankEstimate
      omega
    · intro _ _ h
      have hfalse : 2 ≤ 0 := h 0
      omega

end ZilberPink
