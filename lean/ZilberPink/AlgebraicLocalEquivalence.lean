import ZilberPink.AlgebraicLocalRegular
import ZilberPink.AlgebraicLocalTransverse

/-!
# Regularity of algebraic local rings and complex analytic germs

At a complex point the affine chart and its prime affine closure
have the same germ. The algebraic criterion is independent of the
chosen chart and is invariant under local biholomorphisms.
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set Filter ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) {j : Fin n} (hj : M.rep x j ≠ 0)

theorem regularAt_iff_regularLocalRing {k : ℕ} :
    RegularAt (M.affinePiece j Y) (M.chart j x) k ↔
      IsRegularLocalRing (M.localRing Y hx hj) ∧ k = (Order.height Y).toNat := by
  constructor
  · intro h
    have hk := M.dimension_of_regularAt Y hx hj h
    refine ⟨?_,hk⟩
    let P := M.chartPrime j Y ⟨x,hx,hj⟩
    have hp : M.affinePiece j Y ⊆ PrimeChart.locus P := M.affinePiece_subset j Y _
    have hw : M.chart j x ∈ PrimeChart.locus P := hp ⟨x,hx,hj,rfl⟩
    have hd : ringKrullDim (PrimeChart.Local P hw) = k := by
      change ringKrullDim (M.localRing Y hx hj) = _
      rw [M.localRing_krullDim,hk]
      exact congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) (ENat.coe_toNat (M.height_lt_top Y).ne).symm
    have he : BiholomorphicAt (M.affinePiece j Y) (M.chart j x) (PrimeChart.locus P) (M.chart j x) :=
      ⟨id,id,analyticAt_id,analyticAt_id,rfl,rfl,.of_forall fun _ h => ⟨hp h,rfl⟩,
        (M.eventually_affinePiece j Y ⟨x,hx,hj⟩ hj).mono fun _ he h => ⟨he h,rfl⟩⟩
    exact PrimeChart.regularLocalRing_of_regularAt P hw hd (he.regularAt h)
  · rintro ⟨h,rfl⟩
    exact M.regularAt_of_regularLocalRing Y hx hj h

theorem regularLocalRing_iff_exists_regularAt :
    IsRegularLocalRing (M.localRing Y hx hj) ↔ ∃ k, RegularAt (M.affinePiece j Y) (M.chart j x) k :=
  ⟨fun h => ⟨_,M.regularAt_of_regularLocalRing Y hx hj h⟩,
    fun ⟨_,h⟩ => ((M.regularAt_iff_regularLocalRing Y hx hj).mp h).1⟩

theorem regularLocalRing_iff_immersedPlot :
    IsRegularLocalRing (M.localRing Y hx hj) ↔ Nonempty (M.ImmersedPlot Y x (Order.height Y).toNat) :=
  ⟨fun h => M.immersedPlot_of_regularAt hj (M.regularAt_of_regularLocalRing Y hx hj h),
    fun ⟨P⟩ => ((M.regularAt_iff_regularLocalRing Y hx hj).mp (M.regularAt_of_immersedPlot P hj)).1⟩

theorem regularLocalRing_iff_of_biholomorphicAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Set E} {y : E} (h : BiholomorphicAt (M.affinePiece j Y) (M.chart j x) T y) :
    IsRegularLocalRing (M.localRing Y hx hj) ↔ ∃ k, RegularAt T y k :=
  (M.regularLocalRing_iff_exists_regularAt Y hx hj).trans (exists_congr h.regularAt_iff)

theorem mem_coordinateSingular_iff_not_regularLocalRing [IrreducibleSpace X] :
    x ∈ M.coordinateSingular ↔ ¬ IsRegularLocalRing (M.localRing (whole X) (mem_univ x) hj) :=
  not_congr (M.regularLocalRing_iff_immersedPlot (whole X) (mem_univ x) hj).symm

end
end ZilberPink.Coordinates.ProjectiveModel
