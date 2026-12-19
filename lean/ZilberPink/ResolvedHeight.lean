import ZilberPink.ResolutionAtlas
import ZilberPink.DyadicIndexBoundary

/-!
# Intrinsic and marked Hodge basis heights on a stable model

For any fixed reference marking the cost of transporting an intrinsic
bound is linear in that bound and polynomial in the chart cost of the
subvariety. The proof refines the estimate in DyadicIndexBoundary by
choosing the scale before using the intrinsic bound.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)

include hs hM in
private theorem mark_in_sector (D : M.BoundaryChart) (c : ℕ) :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X),
      y ∈ D.covered → M.SeparatedTests Z u ((u:ℝ)^c) y →
      ∃ s : V.GenericMark x Z, s.height ≤ u^d * V.intrinsicHeight Z := by
  obtain ⟨S,R,b,hR,hS⟩ := D.exists_sector hs hM x
  obtain ⟨C,N,h⟩ := V.sector_intrinsicHeight hs S
  obtain ⟨B,hB⟩ := exists_nat_ge ((1+R)*(1+1/(1:ℝ)))
  refine ⟨(c+1)*N+1,?_⟩
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop b,eventually_ge_atTop B] with u hu hb hb' Z y hy ht
  obtain ⟨p,z,γ,hγ,hz,he⟩ := hS y hy
  have hm := ht.sector_power hR zero_lt_one hz (he u hb) (hB.trans (Nat.cast_le.mpr hb'))
  obtain ⟨_,_,_,_,v,hv,hg,e,he',hp,hle,_⟩ := V.exists_transported_reference hs ht.1 γ
  let s : V.GenericMark x Z := ⟨v,hv,hg,e,he',hp⟩
  refine ⟨s,?_⟩
  have hl := (h p z hz y γ hγ Z v hv hg e he' hp hle).1
  have hu' : (C:ℝ) * (1+‖z‖)^N * V.intrinsicHeight Z ≤ (u:ℝ)^((c+1)*N+1) * V.intrinsicHeight Z := by
    calc
      _ ≤ (u:ℝ) * ((u:ℝ)^(c+1))^N * V.intrinsicHeight Z := by gcongr
      _ = _ := by rw [pow_add (u:ℝ) ((c+1)*N),pow_mul,pow_one]; ring
  change pointBasisHeight V.weight V.label (e.l * V.H v v) ≤ _
  exact_mod_cast hl.trans hu'

include hs hM in
private theorem mark_at_scale :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ Z ∈ M.chartBounded u,
      ∃ s : V.GenericMark x Z, s.height ≤ u^d * V.intrinsicHeight Z := by
  classical
  obtain ⟨C,hC⟩ := M.hasBoundaryAtlas
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  choose m hm using fun D : C => V.mark_in_sector hs hM x D.val c
  obtain ⟨d,hd⟩ := Finite.exists_le m
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop 1,hc,eventually_all.mpr hm] with u hu hc' hb Z hz
  obtain ⟨y,hy⟩ := hc' Z hz
  obtain ⟨D,hD,hy'⟩ := hC y
  obtain ⟨s,he⟩ := hb ⟨D,hD⟩ Z y hy' hy
  exact ⟨s,he.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ hu (hd _)))⟩

include hs hM in
theorem exists_mark_of_intrinsic_height :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ s : V.GenericMark x Z, s.height ≤ (2 + M.chartCost Z)^N * V.intrinsicHeight Z := by
  obtain ⟨d,hd⟩ := V.mark_at_scale hs hM x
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

include hs in
theorem intrinsicHeight_le_mark :
    ∃ C : ℕ, ∀ (Z : Subvariety X) (s : V.GenericMark x Z), V.intrinsicHeight Z ≤ C * s.height := by
  obtain ⟨C,_,h⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q x)
  refine ⟨C,fun Z s => V.intrinsicHeight_le Z ?_⟩
  exact (V.intrinsicBound_transport_iff hs s.mem s.generic s.e s.integral s.isometry _).mpr (h s.frame)

include hs hM in
theorem polynomial_height_iff_marked_on (A : Set (Subvariety X))
    (hA : ∀ Z ∈ A, Chow.DefinedOverAlgebraics M.chow (Z : Set X)) :
    (∃ N : ℕ, ∀ Z ∈ A, V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N) ↔
    ∃ N : ℕ, ∀ Z ∈ A, ∃ s : V.GenericMark x Z, s.height ≤ (2 + M.chartCost Z)^N := by
  constructor
  · rintro ⟨N,hN⟩
    obtain ⟨d,hd⟩ := V.exists_mark_of_intrinsic_height hs hM x
    refine ⟨d+N,fun Z hZ => ?_⟩
    obtain ⟨s,hs⟩ := hd Z (hA _ hZ)
    rw [pow_add]
    exact ⟨s, hs.trans (Nat.mul_le_mul_left _ (hN _ hZ))⟩
  rintro ⟨N,hN⟩
  obtain ⟨C,hC⟩ := V.intrinsicHeight_le_mark hs x
  refine ⟨C+N,fun Z hZ => ?_⟩
  obtain ⟨s,hs⟩ := hN Z hZ
  rw [pow_add]
  exact (hC _ s).trans (Nat.mul_le_mul
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)) hs)

end
end ZilberPink.Coordinates.Variation
