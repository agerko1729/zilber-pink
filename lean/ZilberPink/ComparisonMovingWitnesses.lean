import ZilberPink.ComparisonMovingBases
import ZilberPink.ComparisonMovingBits
import ZilberPink.PointMotionEscape

/-!
# Height witnesses for arbitrary systems with elliptic blocks

Only subpower bit lengths of frozen matches on arithmetic optima
are used. The jet and boundary hypotheses remain separate.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates Factors Filter Precision
noncomputable section

variable {X I : Type} [TopologicalSpace X] [IrreducibleSpace X] [Finite I] {n r : ℕ}
    {M : ProjectiveModel X n} {U : I → UpperCharts M} {V : Variation M r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {S : Set X}

def FrozenMatchBits (V : Variation M r) (U : I → UpperCharts M) (S : Set X) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop,
    ∀ Z ∈ optima V.data.e (M.arithmeticInside S), M.chartCost Z ≤ b → FrozenMatches U Z (2^H b)

theorem DeterminantBits.frozenMatchBits (h : DeterminantBits) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    FrozenMatchBits V U S := by
  obtain ⟨H,hH,hb⟩ := h.frozen U hs hM
  exact ⟨H,hH,hb.mono fun b h Z hZ => h Z hZ.1.2⟩

theorem FrozenMatchBits.height (h : FrozenMatchBits V U S) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ Z ∈ optima V.data.e (M.arithmeticInside S),
      M.chartCost Z ≤ b → V.intrinsicHeight Z ≤ 2^H b := by
  obtain ⟨_,N,hN⟩ := cost_of_frozen_matches hs hM hw U hU
  obtain ⟨H,hH,he⟩ := h
  let k := fun b => max (H b) (bandBits b * 2)
  have hk : Subpower atTop k id := hH.max ((subpower_bandBits tendsto_id).mul (subpower_const tendsto_id 2))
  refine ⟨fun b => k b * N,hk.mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2,he] with b hb he Z hZ hle
  have h₁ : 2+M.chartCost Z ≤ 2^k b :=
    (show 2+M.chartCost Z ≤ b^2 by nlinarith only [hb,hle]).trans
      ((bits_power b 2).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  have h₂ : 2^H b ≤ 2^k b := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  rw [pow_mul]
  exact (hN Z hZ.1.2 _ (he Z hZ hle)).1.trans (Nat.pow_le_pow_left (max_le h₁ h₂) _)

theorem FrozenMatchBits.witnesses (h : FrozenMatchBits V U S) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    V.HasPointHeightWitnesses S := by
  obtain ⟨H,hH,hb⟩ := h.height hs hM hw hU
  exact ⟨H,hH,hb.mono fun _ h Y hY hk _ hx _ => ⟨Y,hx,le_rfl,h Y hY hk⟩⟩

variable {B : ModelObj} {k : ℕ} {W : Fin k → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    {A : Set B.X}

theorem ellipticSum_finite_descent_of_bits (hM : B.M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hb : DeterminantBits)
    (hj : (ellipticSum h).V.HasDropJetPatches A) (he : B.MotionEscapeTest (ellipticSum h).V A) :
    (optima (ellipticSum h).V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima (ellipticSum h).V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h B.smooth
  exact ModelObj.finite_descent_of_displaced_jets hM hA hj
    ((hb.frozenMatchBits B.smooth hM).witnesses B.smooth hM (ellipticSum h).weight hU) he

end
end ZilberPink.Legendre.IsogenyHeight
