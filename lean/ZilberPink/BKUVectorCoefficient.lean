import ZilberPink.BKUVectorCompetitor

/-!
# Losses strictly below one over the tensor width

A bound is only needed along the dyadic bands in the descent.
Both inputs have bounded coordinates at each scale.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

variable {r m k : ℕ} {G : Set (Mat r)}

def BandLoss (G : Set (Mat r)) (m k B a b : ℕ) : Prop :=
  let n := width r m k
  ∀ L ≥ B, ∀ u v : Word r m k → ℤ, (∀ i, |u i| < (2:ℤ)^(n*L)) →
    (∀ i, |v i| ≤ (2:ℤ)^(n*(L+1))) → (∃ i, (2:ℤ)^(n*L) < |v i|) →
    ¬ Fixes G u → Fixes G v → ∃ (T : Operator r) (d : ℕ),
      b*d ≤ b*(n*L+B)+a*(n*(L+1)) ∧ FixedMod T d v ∧ ¬ FixedMod T d u

theorem BandLoss.band {B a b L : ℕ} (h : BandLoss G m k B a b)
    (ha : a*width r m k < b) (hL : b*(B+1) ≤ L) : Band G m k L := by
  let n := width r m k
  have hb : 0 < b := by omega
  have ht : B ≤ L := le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hb)) hL
  intro u v t _ _ hu hv hv' hf he
  by_contra bad
  obtain ⟨T,d,hd,ht,hnt⟩ := h L ht u v hu hv hv' bad hf
  have hd' : d ≤ (n+1)*L := by
    refine le_of_mul_le_mul_left (hd.trans ?_) hb
    change b*(n*L+B)+a*(n*(L+1)) ≤ b*((n+1)*L)
    have he₁ : (a*n+1)*L ≤ b*L := Nat.mul_le_mul_right L ha
    have he₂ : b*B+a*n ≤ L :=
      (Nat.add_le_add_left ha.le _).trans (by simpa only [mul_add,mul_one] using hL)
    nlinarith only [he₁,he₂]
  exact hnt ((ht.multiple t).of_congruent (he.mono hd'))

theorem BandLoss.short {B a b : ℕ} (h : BandLoss G m k B a b)
    (ha : a*width r m k < b) :
    Short G m k ((2:ℝ)^(width r m k*(b*(B+1)))) := by
  have hb : 0 < b := by omega
  exact short_of_bands (by positivity) (fun _ hL => h.band ha hL)

end ZilberPink.Coordinates.Tensor.BKUDetector

namespace ZilberPink.Coordinates.Variation

open Tensor.BKUDetector Filter Precision

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

theorem ShortPointBits.of_bandLoss (z : X) {c d : ℕ} (hc : c*V.testDimension < d)
    {H : ℕ → ℕ} (hH : Subpower atTop H id)
    (h : ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z,
        BandLoss t.group V.testFormat.1 V.testFormat.2 (H b) c d) :
    V.ShortPointBits A := by
  apply ShortPointBits.of_bands z ((subpower_const tendsto_id d).mul (hH.add tendsto_id (subpower_const tendsto_id 1)))
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,fun _ hL => ht.band hc hL⟩

end ZilberPink.Coordinates.Variation
