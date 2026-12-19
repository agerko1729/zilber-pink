import ZilberPink.BBTImmersion

/-!
# Dimension and the reduced local ring of every period-image closure
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
namespace AlgebraicPeriodFactor

variable {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ}
  (F : V.AlgebraicPeriodFactor hs hΓ N)

variable (hl : V.DomainLevel hs z Γ) (Y : Subvariety X)
    {t : T} (ht : t ∈ (F.regular.imageClosure Y : Set T)) {j : Fin m} (hj : N.rep t j ≠ 0)

theorem regular_iff (k : ℕ) :
    Regular (V.periodClosure hΓ Y) (F.embed (N.point t)) k ↔
      IsRegularLocalRing (N.localRing (F.regular.imageClosure Y) ht hj) ∧
      k = (Order.height (F.regular.imageClosure Y)).toNat := by
  rw [F.closure_eq Y, F.regular_image _ ht k, N.regularLocalRing_iff_immersedPlot]

include hl in
theorem period_dimension : V.data.p Y = sdim (F.regular.imageClosure Y) := by
  obtain ⟨_,_,_,p,_,⟨u,hu,hr⟩,_⟩ := (V.geometricDefect_iff hs hΓ hl Y (V.data.δ Y)).mpr rfl
  have hp := V.subperiod_dimension hs hΓ hl Y hr
  change Regular (V.periodClosure hΓ Y) u p at hr
  have hm : u ∈ V.periodClosure hΓ Y := subset_closure hu
  rw [F.closure_eq Y] at hm hr
  obtain ⟨v,hv,rfl⟩ := hm
  have hd := ((F.regular_image (F.regular.imageClosure Y) (t := N.value v) hv p).mp hr).2
  have h : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  unfold sdim
  omega

include hl in
theorem defect_eq : V.data.δ Y = V.data.a Y - sdim (F.regular.imageClosure Y) := by
  rw [← F.period_dimension hl Y]
  rfl

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation
