import ZilberPink.BKUVectorBands
import ZilberPink.BKUVectorPointBits

/-!
# A scalar estimate that allows a loss for the competing Hodge vector

For a fixed width n the test may lose B + floor(h'/(2n))
digits beyond the size in bits of the nonfixed vector.
Here h' measures the size of the competing fixed vector.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

variable {r m k : ℕ} {G : Set (Mat r)}

def CompetitorTest (G : Set (Mat r)) (m k B : ℕ) : Prop :=
  ∀ (h h' : ℕ) (u v : Word r m k → ℤ), (∀ i, |u i| < (2:ℤ)^h) → (∀ i, |v i| ≤ (2:ℤ)^h') →
    ¬ Fixes G u → Fixes G v → ∃ (T : Operator r) (d : ℕ),
      d ≤ h+B+h'/(2*width r m k) ∧ FixedMod T d v ∧ ¬ FixedMod T d u

theorem Congruent.mono {u v : Word r m k → ℤ} {L d : ℕ}
    (h : Congruent L u v) (hd : d ≤ L) : Congruent d u v :=
  fun i => (pow_dvd_pow _ hd).trans (h i)

theorem CompetitorTest.band {B L : ℕ} (h : CompetitorTest G m k B) (hL : 2*B+1 ≤ L) :
    Band G m k L := by
  let n := width r m k
  intro u v t _ _ hu hv _ hf he
  by_contra bad
  obtain ⟨T,d,hd,ht,hnt⟩ := h (n*L) (n*(L+1)) u v hu hv bad hf
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨emptyWord r m k⟩
  have hd' : d ≤ (n+1)*L := by
    change d ≤ n*L+B+n*(L+1)/(2*n) at hd
    rw [mul_comm 2 n,Nat.mul_div_mul_left _ _ hn] at hd
    rw [add_mul,one_mul]
    omega
  exact hnt ((ht.multiple t).of_congruent (he.mono hd'))

theorem CompetitorTest.short {B : ℕ} (h : CompetitorTest G m k B) :
    Short G m k ((2:ℝ)^(width r m k*(2*B+1))) :=
  short_of_bands (by omega) (fun _ hL => h.band hL)

theorem DetectsWithLoss.competitor {S : Set (Operator r)} {B : ℕ} (h : DetectsWithLoss G S m k B) :
    CompetitorTest G m k B := by
  intro a b u v hu _ hf hv
  have he := mt (h _ u hu).mpr hf
  push Not at he
  obtain ⟨T,hT,hn⟩ := he
  exact ⟨T,a+B,Nat.le_add_right _ _,h.fixedMod hv hT,hn⟩

end ZilberPink.Coordinates.Tensor.BKUDetector

namespace ZilberPink.Coordinates.Variation

open Tensor.BKUDetector Filter Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

def CompetitorPointBits (V : Variation M r) (A : Set X) : Prop :=
  ∃ (z : X) (H : ℕ → ℕ), Subpower atTop H id ∧
    ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z,
        CompetitorTest t.group V.testFormat.1 V.testFormat.2 (H b)

theorem ShortPointBits.of_bands (z : X) {H : ℕ → ℕ} (hH : Subpower atTop H id)
    (h : ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z,
        ∀ L ≥ H b, Band t.group V.testFormat.1 V.testFormat.2 L) :
    V.ShortPointBits A := by
  let q := width r V.testFormat.1 V.testFormat.2
  apply ShortPointBits.of_format z ((subpower_const tendsto_id q).mul (hH.add tendsto_id (subpower_const tendsto_id 1)))
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,short_of_bands (Nat.zero_lt_succ (H b)) (fun L hl => ht L ((Nat.le_succ _).trans hl))⟩

theorem CompetitorPointBits.short (h : V.CompetitorPointBits A) : V.ShortPointBits A := by
  obtain ⟨z,H,hH,h⟩ := h
  refine ShortPointBits.of_bands z (((subpower_const tendsto_id 2).mul hH).add tendsto_id
    (subpower_const tendsto_id 1)) ?_
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,fun _ hl => ht.band hl⟩

end
end ZilberPink.Coordinates.Variation
