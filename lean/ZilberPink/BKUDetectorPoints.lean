import ZilberPink.BKUDetectorHeight
import ZilberPink.ComparisonTracePoints
import ZilberPink.CMHeightBudget
import ZilberPink.ResolvedHeight

/-!
# Height bits measured in a single reference lattice

The exponent in the detector estimate is uniform over all marked
subvarieties. For the bit bound only singleton markings are required.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor.BKUDetector Filter Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

/-- Uniform also in the reference polarization and the chosen integral isometry. -/
theorem marked_bits_of_short_detector (hw : V.weight = 0) (m k : ℕ) :
    ∃ N : ℕ, ∀ (z : X) (Y : Subvariety X) (t : V.GenericMark z Y) (b : ℕ),
      HasShortDetector t.group m k (2^b) → t.height ≤ 2^((1+b)*N) := by
  obtain ⟨C,d,hC,h⟩ := polynomial_height V.label m k
  obtain ⟨N,hN⟩ := Legendre.CM.absorb_constant C d
  refine ⟨N,fun z Y t b hs => ?_⟩
  have hp : Polarized 0 V.label (V.Q z) t.frame := hw ▸ t.polarized
  have he : HasShortDetector (pointGroup 0 V.label t.frame) m k (2^b) := by
    simpa only [GenericMark.group,hw] using hs
  have ht : (t.height:ℝ) ≤ C*(1+2^b)^d := by
    simpa only [GenericMark.height,hw] using h _ _ hp _ (by positivity) he
  have hb : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by decide)
  have hm : 1+2^b ≤ (2:ℕ)^(1+b) := by rw [pow_add,pow_one]; omega
  have hq : t.height ≤ (1+2^b)^N :=
    hN (by omega) (by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using ht)
  rw [pow_mul]
  exact hq.trans (Nat.pow_le_pow_left hm _)

/-- One format with a detector, possibly different at each point,
within fixed size bounds. All markings land in one reference lattice. -/
def ShortPointBits (V : Variation M r) (A : Set X) : Prop :=
  ∃ (z : X) (m k : ℕ) (H : ℕ → ℕ), Subpower atTop H id ∧
    ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z, HasShortDetector t.group m k (2^H b)

theorem ShortPointBits.of_formats (hw : V.weight = 0) (z : X)
    {H : ℕ → ℕ} (hH : Subpower atTop H id)
    (h : ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z,
        ∀ j ≤ V.testFormat.2, Short t.group V.testFormat.1 j (2^H b)) :
    V.ShortPointBits A := by
  refine ⟨z,V.testFormat.1,V.testFormat.2,H,hH,?_⟩
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  refine ⟨t,?_⟩
  simp only [GenericMark.group,testFormat,hw] at ht ⊢
  exact hasShortDetector_of_formats t.polarized.basis ht

theorem ShortPointBits.marked (h : V.ShortPointBits A) (hw : V.weight = 0) :
    V.MarkedPointBits A := by
  obtain ⟨z,m,k,H,hH,hb⟩ := h
  obtain ⟨N,hN⟩ := marked_bits_of_short_detector hw m k
  refine ⟨z,fun b => (1+H b)*N,((subpower_const tendsto_id 1).add tendsto_id hH).mul
    (subpower_const tendsto_id _),?_⟩
  filter_upwards [hb] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,hN z Z t (H b) ht⟩

theorem ShortPointBits.witnesses (h : V.ShortPointBits A) (hw : V.weight = 0) (hs : M.Smooth) :
    V.HasPointHeightWitnesses A := by
  apply (h.marked hw).witnesses
  intro z
  obtain ⟨C,hC⟩ := V.intrinsicHeight_le_mark hs z
  refine ⟨C+1,fun Z t => (hC Z t).trans ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)

end
end ZilberPink.Coordinates.Variation
