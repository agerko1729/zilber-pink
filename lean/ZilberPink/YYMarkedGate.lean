import ZilberPink.Trace
import ZilberPink.YYGate

/-!
# The marked shear and arithmetic congruence

The two real copies use the word-translated basis, hence the marked
covector has coordinates `X.row ᵥ* X.P a`. We reduce the scale
contradiction to an upper bound on the entropy in this actual finite
experiment. Neither the returns nor the ADC transport estimate is assumed
in the single-gate lower bound.
-/

namespace ZilberPink.Trace
open Matrix Entropy Filter
noncomputable section

variable {W D : Type*} [Group W] [Fintype D] [DecidableEq D]

abbrev Wire (D : Type*) := Bool × Option D

/-- Add the marked row to the scalar on each real copy. -/
def shearPart {R : Type*} [Zero R] (row : D → R) : Matrix (Wire D) (Wire D) R :=
  fun i j => if i.1 = j.1 ∧ i.2 = none then j.2.elim 0 row else 0

omit [DecidableEq D] in
theorem shearPart_mul {R : Type*} [Ring R] (row col : D → R) :
    shearPart row * shearPart col = 0 := by
  ext i j
  change (∑ k, shearPart row i k * shearPart col k j) = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k.2 = none <;> simp [shearPart, h]

def markedGate (X : Pointed W D ℤ_[2]) (a : W) (t s : ℕ) :
    Matrix (Wire D) (Wire D) (Label t s) :=
  1 + shearPart (red (t + s) ∘ (X.row ᵥ* X.P a))

theorem markedGate_unit (X : Pointed W D ℤ_[2]) (a : W) (t s : ℕ) :
    IsUnit (markedGate X a t s) := by
  let N := shearPart (red (t + s) ∘ (X.row ᵥ* X.P a))
  have hN : N * N = 0 := shearPart_mul _ _
  refine ⟨⟨1 + N, 1 - N, ?_, ?_⟩, rfl⟩
  · simp [add_mul, mul_sub, hN]
  · simp [sub_mul, mul_add, hN]

theorem markedGate_entry (X : Pointed W D ℤ_[2]) (a : W) (e : D) (t s : ℕ) :
    markedGate X a t s (false, none) (false, some e) = red (t+s) (coefficient X e a) := by
  simp [markedGate, shearPart, coefficient]

/-- An actual first discrepancy of marked dyadic coefficients forces
conditional entropy in the level shear. -/
theorem markedGate_lower {X Y : Pointed W D ℤ_[2]} {e : D} {a : W} {c : ℤ}
    (hc : coefficient X e a = c) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (hne : coefficient Y e a ≠ coefficient X e a)
    (hval : (coefficient Y e a - coefficient X e a).valuation = t) :
    (s : ℝ) * Real.log 2 - Real.log (|(c : ℝ)| + 2) ≤ gateEntropy (markedGate Y a t s) := by
  obtain ⟨u, hu, hd⟩ := odd_difference hne hval (show 0 < t + s by omega)
  rw [hc, map_intCast] at hd
  exact gateEntropy_lower _ _ _ ((markedGate_entry _ _ _ _ _).trans hd) hu hst

/-- A quantitative version of the scale reduction. The remaining comparison
input is the indicated excess bound on twice the finite gate entropy. -/
theorem eventual_congruence_of_gateEntropy {H T Z I : Type*} [Fintype H] [Fintype T]
    {G : I → Type*} [∀ i, Group (G i)] [∀ i, MulAction (G i) Z] (l : Filter I) {u : H → W}
    (hu : Subgroup.closure (Set.range u) = ⊤)
    {X : Z → Pointed W D ℤ_[2]} {z : Z} {e : D} {w : T → W} {b : D → T → ℤ_[2]}
    (hnorm : ∀ i (g : G i), Normalized (X (g • z)) e w b)
    (hd : (gram (X z) w b).det ≠ 0)
    (h₄ : ∀ i (g : G i), Agree (red 2) u (X (g • z)) (X z))
    (hb : ∀ i (g : G i), DisplacementBound (fun y => entries u (X y)) (g • ·))
    (hint : ∀ a ∈ tests u w, ∃ c : ℤ, coefficient (X z) e a = c)
    (s q : I → ℕ) (r : I → ℝ) (hr : Tendsto r l atTop) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ))
    (hgate :
      let c := (gram (X z) w b).det.valuation
      let L := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
      ∀ a ∈ tests u w, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ (g : G i) (t : ℕ),
        1 ≤ s i → s i ≤ t → t ≤ max (s i) (q i) + c →
        coefficient (X (g • z)) e a ≠ coefficient (X z) e a →
        (coefficient (X (g • z)) e a - coefficient (X z) e a).valuation = t →
        Nat.card (Set.range (fun h : G i => digits (t + s i) (entries u (X (h • z))))) ≤
          2 ^ (L * (c + 2 * s i)) →
        2 * gateEntropy (markedGate (X (g • z)) a t (s i)) ≤
          (s i : ℝ) * Real.log 2 + ε * r i) :
    ∀ᶠ i in l, ∀ g : G i, Agree (red (q i)) u (X (g • z)) (X z) ∧
      ∀ a, red (q i) (coefficient (X (g • z)) e a) = red (q i) (coefficient (X z) e a) := by
  apply eventual_congruence l hu hnorm hd h₄ hb s q r δ hδ hlarge
  dsimp only
  intro a ha ε hε
  obtain ⟨c, hc⟩ := hint a ha
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let η := ε * Real.log 2 / 2
  have hη : 0 < η := by positivity
  filter_upwards [hgate a ha η hη,
    hr.eventually (eventually_gt_atTop (2 * Real.log (|(c : ℝ)| + 2) / η))]
    with i hi hri g t hs hst ht hne hv hsize
  have hlo := markedGate_lower hc hs hst hne hv
  have hup := hi g t hs hst ht hne hv hsize
  have hsmall := (div_lt_iff₀ hη).mp hri
  apply lt_of_mul_lt_mul_right _ hl.le
  dsimp only [η] at hup hsmall
  nlinarith only [hlo, hup, hsmall]

end
end ZilberPink.Trace
