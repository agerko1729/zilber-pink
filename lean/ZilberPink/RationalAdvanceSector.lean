import ZilberPink.ResolvedHeight
import ZilberPink.ABMDiagonal

/-!
# A sample with polynomial control of its Weil metric

The sample need not have maximal group dimension. This argument uses
the same sector estimate and arithmetic point selection as the bound
for transported basis heights.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)

include hs hM in
private theorem diagonal_in_sector (D : M.BoundaryChart) (c : ℕ) :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X),
      y ∈ D.covered → M.SeparatedTests Z u ((u:ℝ)^c) y →
      ∃ γ : Path (M.point y) (M.point x), ∀ i,
        (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u^d:ℕ) := by
  obtain ⟨S,R,b,hR,hS⟩ := D.exists_sector hs hM x
  obtain ⟨C,N,_,h⟩ := V.sector_diagonal hs S
  obtain ⟨B,hB⟩ := exists_nat_ge ((1+R)*(1+1/(1:ℝ)))
  refine ⟨(c+1)*N+1,?_⟩
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop b,eventually_ge_atTop B] with u hu hb hb' Z y hy ht
  obtain ⟨p,z,γ,hγ,hz,he⟩ := hS y hy
  have hm := ht.sector_power hR zero_lt_one hz (he u hb) (hB.trans (Nat.cast_le.mpr hb'))
  refine ⟨γ,fun i => (h p z hz y γ hγ i).trans ?_⟩
  calc
    _ ≤ (u:ℝ) * ((u:ℝ)^(c+1))^N := by gcongr
    _ = _ := by rw [Nat.cast_pow,pow_add (u:ℝ) ((c+1)*N),pow_mul,pow_one,mul_comm]

include hs hM in
private theorem diagonal_at_scale :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ Z ∈ M.chartBounded u,
      ∃ y ∈ (Z : Set X), ∃ γ : Path (M.point y) (M.point x), ∀ i,
        (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u^d:ℕ) := by
  classical
  obtain ⟨C,hC⟩ := M.hasBoundaryAtlas
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  choose m hm using fun D : C => diagonal_in_sector V hs hM x D.val c
  obtain ⟨d,hd⟩ := Finite.exists_le m
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop 1,hc,eventually_all.mpr hm] with u hu hc' hb Z hz
  obtain ⟨y,hy⟩ := hc' Z hz
  obtain ⟨D,hD,hy'⟩ := hC y
  obtain ⟨s,he⟩ := hb ⟨D,hD⟩ Z y hy' hy
  exact ⟨y,hy.1,s,fun i => (he i).trans (Nat.cast_le.mpr (pow_le_pow_right₀ hu (hd _)))⟩

include hs hM in
theorem exists_marked_sample :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ y ∈ (Z : Set X), ∃ γ : Path (M.point y) (M.point x), ∀ i,
        (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ ((2+M.chartCost Z)^N:ℕ) := by
  obtain ⟨d,hd⟩ := diagonal_at_scale V hs hM x
  obtain ⟨b,hb⟩ := eventually_atTop.mp hd
  refine ⟨(b+1)*d,fun Z hZ => ?_⟩
  let u := (2 + M.chartCost Z)^(b+1)
  have hu (i : ℕ) (hi : i ≤ b+1) : (2 + M.chartCost Z)^i ≤ u :=
    Nat.pow_le_pow_right (by omega) hi
  have hb' : b ≤ u := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.le_add_right 2 (M.chartCost Z)) b)).trans (hu b (by omega))
  have hc : M.chartCost Z ≤ u := by have := hu 1 (by omega); rw [pow_one] at this; omega
  rw [pow_mul]
  exact hb _ hb' Z ((M.chartCost_le_iff hZ _).mp hc)


end
end ZilberPink.Coordinates.RationalAdvance
