import ZilberPink.DyadicIndexHeight
import ZilberPink.ABOUniform

/-!
# Detection on bases with boundary coordinates

A finite boundary cover and stability over the algebraic
numbers turn the intrinsic polynomial estimate into a marked
one. Only one separated sample per arithmetic input is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)

include hs hM in
private theorem reference_in_boundary_chart (D : M.BoundaryChart) (c : ℕ) :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X),
      y ∈ D.covered → M.SeparatedTests Z u ((u:ℝ)^c) y → V.intrinsicHeight Z ≤ u →
      ∃ s : V.GenericMark x Z, s.height ≤ u^d := by
  obtain ⟨S,R,b,hR,hS⟩ := D.exists_sector hs hM x
  obtain ⟨C,N,h⟩ := V.sector_intrinsicHeight hs S
  obtain ⟨B,hB⟩ := exists_nat_ge ((1+R)*(1+1/(1:ℝ)))
  refine ⟨(c+1)*N+2,?_⟩
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop b,eventually_ge_atTop B] with u hu hb hb' Z y hy ht hi
  obtain ⟨p,z,γ,hγ,hz,he⟩ := hS y hy
  have hm := ht.sector_power hR zero_lt_one hz (he u hb) (hB.trans (Nat.cast_le.mpr hb'))
  obtain ⟨_,_,_,_,v,hv,hg,e,he',hp,hle,_⟩ := V.exists_transported_reference hs ht.1 γ
  let s : V.GenericMark x Z := ⟨v,hv,hg,e,he',hp⟩
  refine ⟨s,?_⟩
  have hl := (h p z hz y γ hγ Z v hv hg e he' hp hle).1
  have hu' : (C:ℝ) * (1+‖z‖)^N * V.intrinsicHeight Z ≤ (u:ℝ)^((c+1)*N+2) := by
    calc
      _ ≤ (u:ℝ) * ((u:ℝ)^(c+1))^N * (u:ℝ) := by gcongr
      _ = _ := by rw [pow_add (u:ℝ) ((c+1)*N),pow_mul,pow_two]; ring
  change pointBasisHeight V.weight V.label (e.l * V.H v v) ≤ _
  exact_mod_cast hl.trans hu'

include hs hM in
theorem boundary_reference_height (C : Finset M.BoundaryChart) (hC : ∀ y, ∃ D ∈ C, y ∈ D.covered) :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ Z ∈ M.chartBounded u, V.intrinsicHeight Z ≤ u →
      ∃ s : V.GenericMark x Z, s.height ≤ u^d := by
  classical
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  choose m hm using fun D : C => V.reference_in_boundary_chart hs hM x D.val c
  obtain ⟨d,hd⟩ := Finite.exists_le m
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop 1,hc,eventually_all.mpr hm] with u hu hc' hb Z hz hi
  obtain ⟨y,hy⟩ := hc' Z hz
  obtain ⟨D,hD,hy'⟩ := hC y
  obtain ⟨s,he⟩ := hb ⟨D,hD⟩ Z y hy' hy hi
  exact ⟨s,he.trans (pow_le_pow_right₀ hu (hd _))⟩

include hs hM in
theorem hasLocalGroupDetection_iff_boundary (C : Finset M.BoundaryChart) (hC : ∀ y, ∃ D ∈ C, y ∈ D.covered) :
    V.HasLocalGroupDetection ↔ ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := by
  refine ⟨fun h => h.polynomial hs,?_⟩
  rintro ⟨N,hN⟩
  let z := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨d,h⟩ := V.boundary_reference_height hs hM z C hC
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  apply PolynomialMarkedHeight.localGroup
  refine ⟨z,(b+N+1)*d,fun Z hZ => ?_⟩
  let u := (2 + M.chartCost Z)^(b+N+1)
  have hu (i : ℕ) (hi : i ≤ b+N+1) : (2 + M.chartCost Z)^i ≤ u :=
    Nat.pow_le_pow_right (by omega) hi
  have hb' : b ≤ u := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.le_add_right 2 (M.chartCost Z)) b)).trans (hu b (by omega))
  have hc' : M.chartCost Z ≤ u := by have := hu 1 (by omega); rw [pow_one] at this; omega
  rw [pow_mul]
  exact hb _ hb' Z ((M.chartCost_le_iff hZ _).mp hc') ((hN Z hZ).trans (hu N (by omega)))

end
end ZilberPink.Coordinates.Variation
