import ZilberPink.ComparisonOrbitConclusion

/-!
# The residual isogeny budget on a subvariety

Only pairs of distinct algebraic invariants constant on the whole
subvariety are tested. A single point bounds all those pairs.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates UpperCharts Factors CM
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (U : I → UpperCharts M) (Z : Subvariety X)

def FrozenMatches (b : ℕ) : Prop :=
  ∀ (x : X), x ∈ (Z : Set X) → ∀ i j,
    (∀ y ∈ (Z : Set X), (U i).jValue y = (U i).jValue x) →
    (∀ y ∈ (Z : Set X), (U j).jValue y = (U j).jValue x) →
    IsAlgebraic ℚ ((U i).jValue x) → IsAlgebraic ℚ ((U j).jValue x) →
    (U i).jValue x ≠ (U j).jValue x → ¬QuadraticSlope ((U i).value x x) →
    Related ((U i).value x x) ((U j).value x x) → BoundedMatch ((U i).value x x) ((U j).value x x) b

variable {U Z} {b c : ℕ}

theorem FrozenMatches.mono (h : FrozenMatches U Z b) (hb : b ≤ c) : FrozenMatches U Z c :=
  fun x hx i j hi hj h₁ h₂ hn hq hr => (h x hx i j hi hj h₁ h₂ hn hq hr).mono hb

theorem BoundedMatch.transfer {z w a d : ℂ} (h : BoundedMatch z w b)
    (hz : 0 < z.im) (hw : 0 < w.im) (ha : 0 < a.im) (hd : 0 < d.im)
    (he : Delta.J z + 768 = Delta.J a + 768) (hf : Delta.J w + 768 = Delta.J d + 768) :
    BoundedMatch a d b := by
  obtain ⟨k,hk,hb,ht⟩ := h
  have hh := (correspondence_iff_matches hk hz hw).mpr ht
  rw [he,hf] at hh
  exact ⟨k,hk,hb,(correspondence_iff_matches hk ha hd).mp hh⟩

theorem AlgebraicMatches.frozen {y : X} (h : AlgebraicMatches U y b) (hy : y ∈ (Z : Set X)) :
    FrozenMatches U Z b := by
  intro x _ i j hi hj ha hd hn hq hr
  have hp (t l) := (U l).pos t t ((U l).covers t)
  have he := hi y hy
  have hf := hj y hy
  have hq' : ¬QuadraticSlope ((U i).value y y) := fun h' =>
    hq (Delta.quadratic_of_J_eq (hp x i) (hp y i) h' (add_right_cancel he.symm))
  obtain ⟨d,ht⟩ := exists_boundedMatch (hp x i) (hp x j) hr
  have hm := ht.transfer (hp x i) (hp x j) (hp y i) (hp y j) he.symm hf.symm
  have hh := h i j (he.symm ▸ ha) (hf.symm ▸ hd) (by rwa [he,hf]) hq' (hm.related (hp y i) (hp y j))
  exact hh.transfer (hp y i) (hp y j) (hp x i) (hp x j) he hf

variable (U) [Finite I] [IrreducibleSpace X]

theorem DeterminantBound.frozen (h : DeterminantBound) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ k : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      FrozenMatches U Z ((2+M.chartCost Z)^k) := by
  obtain ⟨a,ha⟩ := hM.exists_small_point
  obtain ⟨k,_,hk⟩ := h.algebraic_matches hs hM U
  refine ⟨a*k,fun Z hZ => ?_⟩
  obtain ⟨y,hy,h₀,h₁⟩ := ha Z hZ
  rw [pow_mul]
  exact ((hk y h₀).frozen hy).mono (Nat.pow_le_pow_left h₁ _)

end
end ZilberPink.Legendre.IsogenyHeight
