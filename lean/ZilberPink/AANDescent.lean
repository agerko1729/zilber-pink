import ZilberPink.AANCover
import ZilberPink.AANContinue

/-!
# Descent of a filtered horizontal Lie isomorphism

A comparison on a connected finite cover of a Zariski open
is assumed flat and bracket preserving. Agreement of the
filtrations on one germ upstairs suffices. This result is
in the complex analytic category of transported filtrations.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Filter Arithmetic
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth}
    {U : Set X} (π : C(Y, ↥(M.value ⁻¹' U))) (y : Y)
    (D : V.MonodromySplit hs (M.value (π y).val))
    (Q : ComplexTransport M.Points (Vec D.s)) (b : M.Points → Vec D.s → Vec D.s → Vec D.s)

theorem filtered_descent (ho : IsOpen U) (hπ : IsCoveringMap π) (hy : (π ⁻¹' {π y}).Finite)
    (hb : Q.Bracket b) (G : M.Points → ℤ → Set (Vec D.s)) (hg : AnalyticSteps Q D.moving.label G)
    (A : Y → Vec D.s ≃ₗ[ℂ] Vec D.s) (hA : ∀ u v, A y (D.E.br ℂ u v) = b (π y).val (A y u) (A y v))
    (ht : ∀ t (γ : Path y t),
      let p := Path.Homotopic.Quotient.mk (γ.map (continuous_subtype_val.comp π.continuous))
      A t * D.moving.variation.complexTransport.along p = Q.along p * A y)
    (hF : ∃ t, ∀ᶠ u in 𝓝 t, ∀ p, A u '' D.moving.variation.fiberSteps (π u).val p = G (π u).val p) :
    ∃! f, D.LieIso Q b f ∧ flagAgreement D.moving.variation.fiberSteps G f = univ ∧
      ∀ t, f (π t).val = A t := by
  let W := D.moving.variation
  let z := M.value (π y).val
  let T : FundamentalGroup Y y →* FundamentalGroup M.Points (M.point (M.value (π y).val)) :=
    M.openCoverLoops π y
  haveI : T.range.FiniteIndex := M.finiteIndex_openCoverLoops π y hs ho hπ hy
  have he (g) (h : g ∈ T.range) (v : Vec D.s) :
      A y ((W.loopChange z g).l.mulVec v) = Q.along g.toPath (A y v) := by
    obtain ⟨a,rfl⟩ := h
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    exact DFunLike.congr_fun (ht y γ) v
  obtain ⟨f,hf,hf₀⟩ := D.exists_lieIso Q b hb T.range (A y) hA he
  have hu (t : Y) : f (π t).val = A t := by
    let γ := PathConnectedSpace.somePath y t
    let p := Path.Homotopic.Quotient.mk (γ.map (continuous_subtype_val.comp π.continuous))
    have hh : f (π t).val * W.complexTransport.along p = Q.along p * f (π y).val := hf.1 p
    change f (π y).val = _ at hf₀
    rw [hf₀] at hh
    exact mul_right_cancel (hh.trans (ht t γ).symm)
  refine ⟨f,⟨hf,?_,hu⟩,fun g h => LieIso.unique D Q b h.1 hf⟩
  apply ProjectiveModel.univ_of_plot_zeros hs (fun h => zerosAt_flagAgreement hs hf.1 W.analyticSteps hg h)
  obtain ⟨t,ht'⟩ := hF
  have hmap : IsOpenMap (fun u => (π u).val) :=
    (ho.preimage M.continuous_value).isOpenMap_subtype_val.comp hπ.isOpenMap
  refine ⟨(π t).val,mem_interior_iff_mem_nhds.mpr (mem_of_superset (hmap.image_mem_nhds ht') ?_)⟩
  rintro _ ⟨s,hs',rfl⟩ p
  change f (π s).val '' _ = _
  rw [hu]
  exact hs' p

end ZilberPink.Coordinates.Variation.MonodromySplit
