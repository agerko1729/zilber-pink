import ZilberPink.BKUBandScales
import ZilberPink.BKUVectorEquivalent

/-!
# Dyadic bands at generic markings of arithmetic optima

One choice of marking for each relative optimum works at all
depths. The height witness for points on it is the optimum itself.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Tensor.BKUDetector
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

/-- The competitors in the optimality test are arithmetic subvarieties of A. -/
def OptimumBands (V : Variation B.M r) (A : Set B.X) : Prop :=
  ∃ (z : B.X) (μ : ∀ Z ∈ optima V.data.e (B.M.arithmeticInside A), V.GenericMark z Z),
    ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, ∀ Z (hz : Z ∈ optima V.data.e (B.M.arithmeticInside A)),
      B.M.chartCost Z ≤ L^(k+1) → Band (μ Z hz).group V.testFormat.1 V.testFormat.2 L

theorem OptimumBands.intrinsic (h : V.OptimumBands A) (hw : V.weight = 0) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop,
      ∀ Z ∈ optima V.data.e (B.M.arithmeticInside A), B.M.chartCost Z ≤ b → V.intrinsicHeight Z ≤ 2^(H b) := by
  obtain ⟨z,μ,hμ⟩ := h
  let P := fun b L : ℕ => ∀ Z (hz : Z ∈ optima V.data.e (B.M.arithmeticInside A)),
    B.M.chartCost Z ≤ b → Band (μ Z hz).group V.testFormat.1 V.testFormat.2 L
  have mono : ∀ {b c L}, b ≤ c → P c L → P b L :=
    fun hbc hh Z hz hb => hh Z hz (hb.trans hbc)
  obtain ⟨H,hH,hh⟩ := (subpower_threshold_iff (P:=P) @mono).mpr hμ
  obtain ⟨C,hC⟩ := V.intrinsicHeight_le_mark B.smooth z
  obtain ⟨N,hN⟩ := marked_bits_of_short_detector hw V.testFormat.1 V.testFormat.2
  let D := fun b => V.testDimension*(H b+1)
  have hD : Subpower atTop D id :=
    (subpower_const tendsto_id _).mul (hH.add tendsto_id (subpower_const tendsto_id _))
  refine ⟨fun b => C+(1+D b)*N,(subpower_const tendsto_id _).add tendsto_id
    (((subpower_const tendsto_id _).add tendsto_id hD).mul (subpower_const tendsto_id _)),?_⟩
  filter_upwards [hh] with b hh Z hz hb
  let t := μ Z hz
  have hs : Short t.group V.testFormat.1 V.testFormat.2 (2^D b) :=
    short_of_bands (Nat.zero_lt_succ (H b)) (fun L hL => hh L ((Nat.le_succ _).trans hL) Z hz hb)
  have ht := hN z Z t (D b) (hasShortDetector_of_format t.polarized.basis hs)
  rw [pow_add]
  exact (hC Z t).trans (Nat.mul_le_mul Nat.lt_two_pow_self.le ht)

theorem OptimumBands.witnesses (h : V.OptimumBands A) (hw : V.weight = 0) :
    V.HasPointHeightWitnesses A := by
  obtain ⟨H,hH,hh⟩ := h.intrinsic hw
  refine ⟨H,hH,?_⟩
  filter_upwards [hh] with b hb Z hz hc x hx _
  exact ⟨Z,hx,le_rfl,hb Z hz hc⟩

theorem optimumBands_of_finite (V : Variation B.M r) (hB : B.M.StableOverAlgebraics)
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite) : V.OptimumBands A := by
  classical
  let z := Classical.choice (inferInstance : Nonempty B.X)
  obtain ⟨_,he⟩ := V.exists_mark_of_intrinsic_height B.smooth hB z
  let S := optima V.data.e (B.M.arithmeticInside A)
  let μ (Z : Subvariety B.X) (hz : Z ∈ S) : V.GenericMark z Z := (he Z hz.1.2).choose
  letI : Finite S := hf.to_subtype
  obtain ⟨N,hN⟩ := point_detects V.weight V.label V.testFormat.1 V.testFormat.2
  have ht (Z : S) : ∀ᶠ L : ℕ in atTop, Band (μ Z Z.property).group V.testFormat.1 V.testFormat.2 L := by
    let t := μ Z Z.property
    have hh := hN t.polarized (Nat.lt_two_pow_self (n:=t.height)).le
    exact (eventually_ge_atTop _).mono fun L hL => hh.competitor.band hL
  refine ⟨z,μ,fun _ => ?_⟩
  filter_upwards [eventually_all.mpr ht] with L hL Z hz _
  exact hL ⟨Z,hz⟩

end
end ZilberPink.Coordinates.Variation
