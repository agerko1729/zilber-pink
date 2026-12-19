import ZilberPink.SPProductPlot

/-!
# Algebraic dimension of a Segre product

Compare the dimensions of immersed local plots at a point
simultaneously generic for the two factors and their product.
The subvarieties can be singular.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Module
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d e : ℕ}

private theorem dim_le {M : ProjectiveModel X n} {Z : Subvariety X} {x : X}
    (A : M.ImmersedPlot Z x d) (B : M.ImmersedPlot Z x e) : d ≤ e := by
  let f := M.chart A.j ∘ B.g
  let q := B.q ∘ M.chart B.j ∘ A.g
  have h₀ : q 0 = 0 := by simp only [q, Function.comp_apply, A.center, B.origin]
  have ha : M.rep (A.g 0) B.j ≠ 0 := by simpa only [A.center, B.center] using B.chart.self_of_nhds
  have hb : M.rep (B.g 0) A.j ≠ 0 := by simpa only [A.center, B.center] using A.chart.self_of_nhds
  have hq : AnalyticAt ℂ q 0 :=
    B.analytic.comp_of_eq (A.plot.analytic_chart ha) (congrArg (M.chart B.j) A.center)
  have hf : AnalyticAt ℂ f (q 0) := by rw [h₀]; exact B.plot.analytic_chart hb
  have he : M.chart A.j ∘ A.g =ᶠ[𝓝 0] f ∘ q := by
    have hn : M.Near (A.g 0) (fun u => u ∈ (Z : Set X) →
        M.rep u B.j ≠ 0 ∧ B.g (B.q (M.chart B.j u)) = u) := by rw [A.center]; exact B.recovers
    filter_upwards [A.plot.eventually_of_near hn, A.lands] with t ht hu
    exact congrArg (M.chart A.j) (ht hu).2.symm
  have hi : Function.Injective (fderiv ℂ q 0).toLinearMap := by
    intro u v h
    apply A.immersed
    rw [he.fderiv_eq, fderiv_comp 0 hf.differentiableAt hq.differentiableAt]
    exact congrArg (fderiv ℂ f (q 0)) h
  simpa only [Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hi

variable [IrreducibleSpace X] [IrreducibleSpace T] (M : ProjectiveModel X n) (N : ProjectiveModel T m)
    (Z : Subvariety X) (Y : Subvariety T)

theorem height_productVariety :
    (Order.height (M.productVariety N Z Y)).toNat = (Order.height Z).toNat + (Order.height Y).toNat := by
  let W := M.productVariety N Z Y
  obtain ⟨U, hU, hu, hA⟩ := M.generic_immersedPlot Z
  obtain ⟨V, hV, hv, hB⟩ := N.generic_immersedPlot Y
  obtain ⟨R, hR, hr, hC⟩ := (M.segre N).generic_immersedPlot W
  let E := M.productSet N Uᶜ Vᶜ
  have ho : IsOpen E := (hU.isOpen_compl.preimage (M.regular_fst N).continuous).inter
    (hV.isOpen_compl.preimage (M.regular_snd N).continuous)
  obtain ⟨a, ha, ha'⟩ := not_subset.mp hu
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hv
  obtain ⟨c, hc, hc'⟩ := not_subset.mp hr
  obtain ⟨z, hz, he, hr⟩ := W.isIrreducible.2 _ _ ho hR.isOpen_compl
    ⟨⟨a, b⟩, ⟨ha, hb⟩, ha', hb'⟩ ⟨c, hc, hc'⟩
  obtain ⟨A⟩ := hA _ hz.1 he.1
  obtain ⟨B⟩ := hB _ hz.2 he.2
  obtain ⟨C⟩ := hC z hz hr
  obtain ⟨P⟩ := A.exists_product B
  exact (dim_le C P).antisymm (dim_le P C)

theorem sdim_productVariety : sdim (M.productVariety N Z Y) = sdim Z + sdim Y := by
  rw [sdim, height_productVariety, Nat.cast_add]
  rfl

end ZilberPink.Coordinates.ProjectiveModel
