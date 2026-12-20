import ZilberPink.ComparisonMovingControl

/-!
# Integral Hodge bases at every group-generic point

The budget includes the chart cost of the subvariety, and tests only
matches of distinct algebraic modular invariants constant on it. A
single marking at each group-generic point works in every tensor format.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {I : Type} [Finite I] {V : Variation M r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem cost_of_frozen_matches (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hw : V.weight = 1)
    (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    ∃ (N : ℕ → ℕ → ℕ) (k : ℕ), ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∀ b, FrozenMatches U Z b → let c := max (2+M.chartCost Z) b
        V.intrinsicHeight Z ≤ c^k ∧ ∀ y ∈ (Z : Set X), V.dimPointLie y = V.data.g Z →
          V.MarkedBasisBound Q y (fun m j => c^N m j) := by
  obtain ⟨d,hd,hc⟩ := control_of_frozen_matches U hs hM
  obtain ⟨N,hN⟩ := bases_of_control (M:=M) r
  let t := fun m j => d*N m j
  obtain ⟨k,hk⟩ := height_of_bases V Q t
  refine ⟨t,k,fun Z hZ b hb => ?_⟩
  obtain ⟨x,hx⟩ := exists_valuePattern U hs Z
  have hg := hx.maximal hs hw hU
  let c := max (2+M.chartCost Z) b
  have h₂ : 2 ≤ c := (Nat.le_add_right ..).trans (le_max_left ..)
  have hB : V.MarkedBasisBound Q x (fun m j => c^t m j) := by
    have ha : 2 ≤ c^d := h₂.trans (Nat.le_self_pow hd.ne' _)
    simpa only [t,pow_mul] using hN hw (hU x) ha (hc hZ hx b hb)
  exact ⟨hk hx.mem hg h₂ hB,fun y hy hm => hB.transfer hs hx.mem hy hg hm⟩

theorem optimalHeightBound_of_frozen_matches (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x))
    {S : Set X} {k : ℕ}
    (hf : ∀ Z ∈ optima V.data.e (M.arithmeticInside S), FrozenMatches U Z ((2+M.chartCost Z)^k)) :
    V.OptimalHeightBound S := by
  obtain ⟨_,d,hd⟩ := cost_of_frozen_matches hs hM hw U hU
  refine ⟨(k+1)*d,fun Z hZ => ?_⟩
  rw [pow_mul]
  exact (hd Z hZ.1.2 _ (hf Z hZ)).1.trans (Nat.pow_le_pow_left
    (max_le (Nat.le_self_pow (Nat.succ_ne_zero k) _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))) _)

theorem DeterminantBound.subvariety_bases (h : DeterminantBound) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    ∃ (N : ℕ → ℕ → ℕ) (k : ℕ), ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2+M.chartCost Z)^k ∧ ∀ y ∈ (Z : Set X), V.dimPointLie y = V.data.g Z →
        V.MarkedBasisBound Q y (fun m j => (2+M.chartCost Z)^N m j) := by
  obtain ⟨a,hc⟩ := h.frozen U hs hM
  obtain ⟨N,k,hN⟩ := cost_of_frozen_matches hs hM hw U hU
  refine ⟨fun m j => (a+1)*N m j,(a+1)*k,fun Z hZ => ?_⟩
  have hb : FrozenMatches U Z ((2+M.chartCost Z)^(a+1)) :=
    (hc Z hZ).mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ a))
  have hh := hN Z hZ _ hb
  rw [max_eq_right (Nat.le_self_pow (Nat.succ_ne_zero a) _)] at hh
  simpa only [pow_mul] using hh

variable {k : ℕ} {W : Fin k → Variation M 2} (h : ∀ i, (W i).IsElliptic)

theorem ellipticSum_cost_of_frozen (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (U : Fin k → UpperCharts M)
      (N : ℕ → ℕ → ℕ) (t : ℕ), (∀ x, MarkedBlocks (ellipticSum h).V Q x (fun i => (U i).value x x)) ∧
      ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) → ∀ b, FrozenMatches U Z b →
        let c := max (2+M.chartCost Z) b
        (ellipticSum h).V.intrinsicHeight Z ≤ c^t ∧ ∀ y ∈ (Z : Set X),
          (ellipticSum h).V.dimPointLie y = (ellipticSum h).V.data.g Z →
          (ellipticSum h).V.MarkedBasisBound Q y (fun m j => c^N m j) := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h hs
  obtain ⟨N,t,ht⟩ := cost_of_frozen_matches hs hM (ellipticSum h).weight U hU
  exact ⟨Q,U,N,t,hU,ht⟩

theorem ellipticSum_subvariety_bases (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hb : DeterminantBound) :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (N : ℕ → ℕ → ℕ) (t : ℕ),
      ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
        (ellipticSum h).V.intrinsicHeight Z ≤ (2+M.chartCost Z)^t ∧ ∀ y ∈ (Z : Set X),
          (ellipticSum h).V.dimPointLie y = (ellipticSum h).V.data.g Z →
          (ellipticSum h).V.MarkedBasisBound Q y (fun m j => (2+M.chartCost Z)^N m j) := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h hs
  exact ⟨Q,hb.subvariety_bases hs hM (ellipticSum h).weight U hU⟩

end
end ZilberPink.Legendre.IsogenyHeight
