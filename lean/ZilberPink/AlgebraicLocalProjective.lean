import ZilberPink.AlgebraicLocalHeight
import ZilberPink.UFImageDimension
import ZilberPink.AAGOpenClosed
import ZilberPink.SPRegular
import ZilberPink.GenericImmersion

/-!
# Local Krull dimension in every nonempty projective chart
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set Function
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

private theorem coheight_chartPrime_of_all [IrreducibleSpace X] (j : Fin n) (hj : ∀ x, M.rep x j ≠ 0)
    (Y : Subvariety X) (hY : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) :
    Order.coheight (M.chartPrime j Y hY) = Order.height Y := by
  apply le_antisymm
  · obtain ⟨d,q,hb,hq,hc⟩ := PrimeChart.exists_chart_coheight (M.chartPrime j Y hY)
    have hn : ¬ ∀ x ∈ (Y : Set X), M.rep x j ≠ 0 → MvPolynomial.eval (M.chart j x) q = 0 :=
      fun he => hq ((M.mem_chartPrime _ _ _ _).mpr he)
    push Not at hn
    obtain ⟨x,hx,_,hv⟩ := hn
    obtain ⟨c⟩ := hc _ (M.affinePiece_subset j Y hY ⟨x,hx,hj x,rfl⟩) hv
    obtain ⟨P⟩ := M.immersedPlot_of_chart (hj x) c
    have hd := M.immersion_dim_le (M.height_lt_top (whole X)) P.lands P.chart
      (P.plot.analytic_chart P.chart.self_of_nhds) P.immersed
    change (d : ℤ) ≤ (Order.height Y).toNat at hd
    apply hb.trans
    rw [← ENat.coe_toNat (M.height_lt_top Y).ne]
    exact_mod_cast (show d ≤ (Order.height Y).toNat by omega)
  have h (Z : Subvariety X) : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0 := by
    obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
    exact ⟨x,hx,hj x⟩
  let f := fun Z : Subvariety X => OrderDual.toDual (M.chartPrime j Z (h Z))
  have hf : StrictMono f := fun U V he => (M.chartPrime_lt_iff (h U) (h V)).mpr he
  exact Order.height_le_height_apply_of_strictMono _ hf Y

theorem coheight_chartPrime_eq_height (j : Fin n) (Y : Subvariety X)
    (hY : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) :
    Order.coheight (M.chartPrime j Y hY) = Order.height Y := by
  let S := {x | M.rep x j ≠ 0} ∩ (Y : Set X)
  have ho := M.isOpen_chartDomain j
  have hir : IsIrreducible S := by
    obtain ⟨x,hx,hx'⟩ := hY
    refine ⟨⟨x,hx',hx⟩,fun U V hU hV ⟨u,⟨hu,hu'⟩,hu''⟩ ⟨v,⟨hv,hv'⟩,hv''⟩ => ?_⟩
    obtain ⟨w,hw,⟨hw₁,hw₂⟩,_,hw₃⟩ := Y.isIrreducible.2 _ _ (ho.inter hU)
      (ho.inter hV) ⟨u,hu',hu,hu''⟩ ⟨v,hv',hv,hv''⟩
    exact ⟨w,⟨hw₁,hw⟩,hw₂,hw₃⟩
  letI := Subtype.irreducibleSpace hir
  let K := M.onOpenClosed ho Y.isClosed
  let i := (M.sameCoordinates_onOpenClosed ho Y.isClosed).regular
  let Z := whole ↥S
  have he : i.imageClosure Z = Y := by
    apply SetLike.coe_injective
    change closure ((Subtype.val : S → X) '' univ) = (Y : Set X)
    rw [image_univ,Subtype.range_val]
    refine Subset.antisymm (closure_minimal inter_subset_right Y.isClosed) fun y hy => ?_
    apply mem_closure_iff.mpr
    intro U hU hy'
    obtain ⟨w,hw,hw',hw''⟩ := Y.isIrreducible.2 U _ hU ho ⟨y,hy,hy'⟩ hY
    exact ⟨w,hw',hw'',hw⟩
  have hj : ∀ x : S, K.rep x j ≠ 0 := fun x => x.property.1
  have hZ : ∃ x ∈ (Z : Set ↥S), K.rep x j ≠ 0 := by
    obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
    exact ⟨x,hx,hj x⟩
  have hp : K.chartPrime j Z hZ = M.chartPrime j Y hY := by
    apply PrimeSpectrum.ext
    ext p
    rw [K.mem_chartPrime,M.mem_chartPrime]
    exact ⟨fun h x hx h₀ => h ⟨x,h₀,hx⟩ (mem_univ _) h₀,fun h x _ h₀ => h x.val x.property.2 h₀⟩
  rw [← hp,K.coheight_chartPrime_of_all j hj]
  have hu := i.sdim_imageClosure_eq_of_injOn Z Subtype.val_injective.injOn
  rw [he,sdim,sdim] at hu
  rw [← ENat.coe_toNat (K.height_lt_top Z).ne,← ENat.coe_toNat (M.height_lt_top Y).ne]
  exact_mod_cast hu.symm

abbrev localRing (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X))
    {j : Fin n} (hj : M.rep x j ≠ 0) :=
  PrimeChart.Local (M.chartPrime j Y ⟨x,hx,hj⟩)
    (M.affinePiece_subset j Y _ (show M.chart j x ∈ M.affinePiece j Y from ⟨x,hx,hj,rfl⟩))

theorem localRing_krullDim (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X))
    {j : Fin n} (hj : M.rep x j ≠ 0) :
    ringKrullDim (M.localRing Y hx hj) = (Order.height Y : WithBot ℕ∞) := by
  unfold localRing
  rw [PrimeChart.local_krullDim,PrimeChart.coord_krullDim,M.coheight_chartPrime_eq_height]

end
end ZilberPink.Coordinates.ProjectiveModel
