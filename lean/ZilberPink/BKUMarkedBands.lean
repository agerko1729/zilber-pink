import ZilberPink.BKUPathBits
import ZilberPink.BKUBandScales
import ZilberPink.BKUVectorEquivalent

/-!
# The point estimate as dyadic congruences in a single choice of reference paths
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open Tensor.BKUDetector PrimeChart Precision

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z : (obj p hp).X} {γ : PathChoice z}

/-- Only finitely many sites occur at each budget. -/
theorem finite_budget_points (B : ModelObj) (b : ℕ) :
    {x : B.X | B.M.pointsOf (fun _ => x) 0 ∈ B.M.chartBounded b}.Finite := by
  let f := fun x : B.X => B.M.pointsOf (fun _ => x) 0
  have hi : Injective f := by
    intro x y he
    have hx : x ∈ (f x : Set B.X) := mem_singleton x
    rw [he] at hx
    exact hx
  exact (B.M.chartBounded_finite b).preimage hi.injOn

def MarkedBand (V : Variation (obj p hp).M r) (γ : PathChoice z) (A : Set (obj p hp).X) (b L : ℕ) : Prop :=
  ∀ x ∈ A, (obj p hp).M.pointsOf (fun _ => x) 0 ∈ (obj p hp).M.chartBounded b →
    Band (pathMark V γ x).group V.testFormat.1 V.testFormat.2 L

/-- For each fixed polynomial budget, all sufficiently deep bands
must pass. There is no auxiliary height function to choose. -/
def MarkedBands (V : Variation (obj p hp).M r) (γ : PathChoice z) (A : Set (obj p hp).X) : Prop :=
  ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, MarkedBand V γ A (L^(k+1)) L

theorem ControlledPaths.shortPointBits_iff_bands (hγ : ControlledPaths V γ)
    (ha : ArithmeticProjection.Algebraic p) (hw : V.weight = 0) (A : Set (obj p hp).X) :
    V.ShortPointBits A ↔ MarkedBands V γ A := by
  have hm : ∀ {b c L}, b ≤ c → MarkedBand V γ A c L → MarkedBand V γ A b L :=
    fun h hh x hx hz => hh x hx ((obj p hp).M.chartBounded_mono h hz)
  rw [MarkedBands,← subpower_threshold_iff (P:=MarkedBand V γ A) @hm]
  constructor
  · intro h
    obtain ⟨H,hH,hb⟩ := hγ.marked_bits ha (h.marked hw)
    obtain ⟨N,hN⟩ := point_detects V.weight V.label V.testFormat.1 V.testFormat.2
    have he := (subpower_const tendsto_id (2*N)).mul ((subpower_const tendsto_id 1).add tendsto_id hH)
    refine ⟨fun b => 2*N*(1+H b)+1,he.add tendsto_id (subpower_const tendsto_id 1),?_⟩
    filter_upwards [hb] with b hh L hL x hx hz
    have hv := hN (pathMark V γ x).polarized (hh x hx hz)
    exact hv.competitor.band (by simpa only [mul_assoc] using hL)
  · rintro ⟨H,hH,hb⟩
    apply Variation.ShortPointBits.of_bands z hH
    filter_upwards [hb] with b hh x hx Z hZ
    exact ⟨pathMark V γ x,fun L hL => hh L hL x hx hZ⟩

end AffinePrincipal

end
end ZilberPink.Coordinates
