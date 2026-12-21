import ZilberPink.BKUCrossTwo

/-!
# Finiteness of retaining divisors from the two-line estimate

The dimension criterion includes products with an unused
parameter space and inputs mapping with uniformly bounded
fiber dimension to a product of lines.
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation
noncomputable section
open Classical
variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X)

def divisors : Set (Subvariety B.X) :=
  {Z | Z ≤ Y ∧ Retains L Z Y ∧ sdim Y ≤ sdim Z + 1 ∧ (sum (systems L)).V.data.e Z < (sum (systems L)).V.data.e Y}

variable {L Y} {k : ℤ}

theorem divisor_maximal {Z : Subvariety B.X} (hz : Z ∈ divisors L Y)
    (hf : FiberBound L.toFinset Z k) (hk : k + L.toFinset.card ≤ sdim Z + 1) :
    Z ∈ maximalMembers (doubleDrops L Y) := by
  obtain ⟨hle, hr, hd, he⟩ := hz
  have hm := sdim_strictMono B.smooth.1
  have hlt : Z < Y := lt_of_le_of_ne hle fun h => he.ne (congrArg _ h)
  have hdim := hm hlt
  simp only [Variation.source_defect_sdim] at he
  have hl : (sum (systems L)).V.data.a Z < (sum (systems L)).V.data.a Y := by omega
  obtain ⟨U, hU, V, hV, hpair⟩ := (PairDrop.lt_iff (B := B) (systems L) hle).mp hl
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hU
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hV
  have ht := loss_eq_pair hle hr hf hk ha hb hpair
  unfold PairLoss.loss at ht
  refine ⟨⟨hle, a, ha, b, hb, hr a ha, hr b hb, by omega⟩, fun T hT hzt => ?_⟩
  have hd' := doubleDrops_loss L Y hT
  have hty : T < Y := lt_of_le_of_ne hT.1 (fun eq => by rw [eq] at hd'; omega)
  have h₁ := hm hzt
  have h₂ := hm hty
  omega

theorem FiniteDoublePairs.divisors_finite (h : FiniteDoublePairs L)
    (hf : FiberBound L.toFinset Y k) (hk : k + L.toFinset.card ≤ sdim Y) :
    (divisors L Y).Finite :=
  (h.finiteLocus Y).1.subset fun _ hz => divisor_maximal hz (hf.mono hz.1) (hk.trans hz.2.2.1)

/-- If the coordinates jointly separate points, the fiber
bound is zero. No dominance of a single axis is assumed. -/
theorem fiberBound_of_separates
    (hi : ∀ x ∈ (Y : Set B.X), ∀ y ∈ (Y : Set B.X), (∀ a ∈ L, a.f x = a.f y) → x = y) :
    FiberBound L.toFinset Y 0 := by
  intro Z hle hv
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  have he : Z ≤ ZilberPink.point x := by
    intro y hy
    refine mem_singleton_iff.mpr (hi y (hle hy) x (hle hx) (fun a ha => ?_))
    exact not_ne_iff.mp fun hn => hv a (List.mem_toFinset.mpr ha) ⟨y, hy, x, hx, hn⟩
  exact ((sdim_strictMono B.smooth.1).monotone he).trans_eq (B.point_dim x)

theorem FiniteDoublePairs.divisors_of_separates (h : FiniteDoublePairs L)
    (hi : ∀ x ∈ (Y : Set B.X), ∀ y ∈ (Y : Set B.X), (∀ a ∈ L, a.f x = a.f y) → x = y)
    (hd : (L.length : ℤ) ≤ sdim Y) : (divisors L Y).Finite := by
  have hh := List.toFinset_card_le L
  exact h.divisors_finite (fiberBound_of_separates hi) (by omega)

end
end ZilberPink.Coordinates.LineProduct
