import ZilberPink.ResolvedHeight

/-!
# Short generic markings realized by actual paths

For an arithmetic subvariety, the sector height bound
allows any specified point of maximal group dimension.
The path can then transport other systems simultaneously.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)

include hs hM in
private theorem path_in_sector (D : M.BoundaryChart) (c : ℕ) :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X),
      y ∈ D.covered → M.SeparatedTests Z u ((u:ℝ)^c) y →
      ∀ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z → ∃ τ : Path (M.point v) (M.point x),
        pointBasisHeight V.weight V.label (V.transportedFrame τ).val ≤ u^d * V.intrinsicHeight Z := by
  obtain ⟨S,R,b,hR,hS⟩ := D.exists_sector hs hM x
  obtain ⟨C,N,h⟩ := V.sector_transported_height hs S
  obtain ⟨B,hB⟩ := exists_nat_ge ((1+R)*(1+1/(1:ℝ)))
  refine ⟨(c+1)*N+1,?_⟩
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop b,eventually_ge_atTop B] with u hu hb hb' Z y hy ht v hv hg
  obtain ⟨p,z,γ,hγ,hz,he⟩ := hS y hy
  have hm := ht.sector_power hR zero_lt_one hz (he u hb) (hB.trans (Nat.cast_le.mpr hb'))
  obtain ⟨δ,_,_,he'⟩ := h p z hz y γ hγ Z v ht.1 hv hg
  refine ⟨δ.trans γ,?_⟩
  have hl := he'.1
  have hu' : (C:ℝ) * (1+‖z‖)^N * V.intrinsicHeight Z ≤ (u:ℝ)^((c+1)*N+1) * V.intrinsicHeight Z := by
    calc
      _ ≤ (u:ℝ) * ((u:ℝ)^(c+1))^N * V.intrinsicHeight Z := by gcongr
      _ = _ := by rw [pow_add (u:ℝ) ((c+1)*N),pow_mul,pow_one]; ring
  exact_mod_cast hl.trans hu'

include hs hM in
private theorem path_at_scale :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ Z ∈ M.chartBounded u,
      ∀ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z → ∃ τ : Path (M.point v) (M.point x),
        pointBasisHeight V.weight V.label (V.transportedFrame τ).val ≤ u^d * V.intrinsicHeight Z := by
  classical
  obtain ⟨C,hC⟩ := M.hasBoundaryAtlas
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  choose m hm using fun D : C => V.path_in_sector hs hM x D.val c
  obtain ⟨d,hd⟩ := Finite.exists_le m
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop 1,hc,eventually_all.mpr hm] with u hu hc' hb Z hz v hv hg
  obtain ⟨y,hy⟩ := hc' Z hz
  obtain ⟨D,hD,hy'⟩ := hC y
  obtain ⟨s,he⟩ := hb ⟨D,hD⟩ Z y hy' hy v hv hg
  exact ⟨s,he.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ hu (hd _)))⟩

include hs hM in
theorem exists_path_of_intrinsic_height :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∀ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z → ∃ τ : Path (M.point v) (M.point x),
        pointBasisHeight V.weight V.label (V.transportedFrame τ).val ≤ (2 + M.chartCost Z)^N * V.intrinsicHeight Z := by
  obtain ⟨d,hd⟩ := V.path_at_scale hs hM x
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
end ZilberPink.Coordinates.Variation
