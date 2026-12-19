import ZilberPink.ABHArithmetic
import ZilberPink.AARInput

/-!
# Comparison at a polynomially enlarged scale

Precision at any diverging scale bounded by a fixed power
of the intrinsic scale is sufficient for the contradiction.
The power may depend on the entire sequence.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {A : Set X} {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X}

/-- A precision input at a new scale, with bounded growth
relative to the intrinsic scale of the sequence. -/
def HasAffineWithinPower (I : Ultrafilter ℕ) (Z : ℕ → Subvariety X) : Prop :=
  ∃ (u : ℕ → ℕ) (g : ℝ) (k : ℕ), Tendsto u (I : Filter ℕ) atTop ∧ 0 ≤ g ∧
    (∀ᶠ a in (I : Filter ℕ), u a ≤ V.intrinsicScale (Z a)^k) ∧ Nonempty (V.AffineInput I u g Z)

theorem not_affineWithinPower_of_optima (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (he : V.HasIntrinsicEstimate A)
    (hI : (I : Filter ℕ) ≤ atTop) (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A)) :
    ¬ V.HasAffineWithinPower I Z := by
  rintro ⟨u,g,k,hu,hg,hpow,⟨e⟩⟩
  obtain ⟨ht,hl⟩ := e.arithmetic_optimal_lowCuts ⟨hg,hu⟩ hM hA (.of_forall hz)
  have hh := he I u Z hI hu (fun a => (hz a).1) ht hl
  obtain ⟨a,ha,ha'⟩ := (((hl.max hh) (2*k+1)).and hpow).exists
  let b := max (M.chartCost (Z a)) (V.intrinsicHeight (Z a))
  have hb : 1 < b := (V.two_le_intrinsicHeight (Z a)).trans (le_max_right _ _)
  have h : b^(2*k+1) ≤ (b^2)^k := ha.trans ha'
  rw [← pow_mul] at h
  exact h.not_gt (pow_lt_pow_right₀ hb (by omega))

theorem arithmetic_finite_of_affine_growth (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (he : V.HasIntrinsicEstimate A)
    (hp : ∀ Z : ℕ → Subvariety X, (∀ i, Z i ∈ optima V.data.e (M.arithmeticInside A)) →
      (∀ i, i + 2 ≤ M.chartCost (Z i)) → ∃ I : Ultrafilter ℕ, (I : Filter ℕ) ≤ atTop ∧ V.HasAffineWithinPower I Z) :
    (optima V.data.e (M.arithmeticInside A)).Finite := by
  classical
  by_contra hn
  have h (i : ℕ) : ∃ Z ∈ optima V.data.e (M.arithmeticInside A), i + 2 ≤ M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (M.chartBounded_finite (i + 2)).subset
      (fun Z hZ => (M.chartCost_le_iff hZ.1.2 _).mp (ht Z hZ).le)
  choose Z hz hc using h
  obtain ⟨I,hI,hp⟩ := hp Z hz hc
  exact V.not_affineWithinPower_of_optima hM hA he hI hz hp

variable {V}

theorem HasDisplacedPatches.affineWithinPower (hp : V.HasDisplacedPatches A)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hI : (I : Filter ℕ) ≤ atTop)
    (hc : ∀ a, a + 2 ≤ M.chartCost (Z a)) {x : X} (hx : x ∈ A) {c : ℕ} {b : ℕ → X}
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ j, M.rep x j ≠ 0 → M.BaseSamples I (V.intrinsicScale ∘ Z) c j Z b) : V.HasAffineWithinPower I Z := by
  have hu := V.tendsto_intrinsicScale hI hc
  let k := 5*(2+(n+r*r+r*r))
  obtain ⟨d,L,D,hD⟩ := hp x hx
  obtain ⟨g,hg,hl⟩ := hD I _ hI hu (max (c : ℝ) (k : ℝ))
  have hg' : (c : ℝ) < g := (le_max_left _ _).trans_lt hg
  have hk' : (k : ℝ) ≤ g := (le_max_right _ _).trans hg.le
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  refine ⟨_,g,1,hu,(Nat.cast_nonneg _).trans hg'.le,.of_forall fun a => (pow_one _).ge,?_⟩
  exact D.exists_affineInput hs hM ⟨Nat.cast_nonneg _,hu⟩ hg' hk' ht (hb _ hj)
    (V.eventually_mul_intrinsicHeight hI hc) hl

end ZilberPink.Coordinates.Variation
