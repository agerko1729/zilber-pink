import ZilberPink.TotalFamilyBranch

/-! Continuation along a prescribed path is analytic in the parameters and independent of the ambient punctured plane. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Set Filter Function Matrix Coordinates Infinitesimal PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : BoundaryFamily.Data E r} {s : E} {P : Set ℂ} {x y : P}

theorem exists_path_endpoint (hr : H.Regular s) (hP : H.D s = P) (hx : H.x = x.val)
    (γ : Path x y) :
    ∃ M : E → Mat r, AnalyticAt ℂ M s ∧ ∀ᶠ t in 𝓝 s, H.reaches t y.val (M t) ∧
      ∀ (D : Set ℂ) (ha : AnalyticOnNhd ℂ (H.coeff t) D) (b c : D) (δ : Path b c),
        (∀ i, (δ i).val = (γ i).val) → (linearTable ha).transport.move δ (H.L t) = M t := by
  have hγ (i : I) : (γ i).val ∈ H.D s := hP.symm ▸ (γ i).property
  have ha (i : I) := hr.analytic.self_of_nhds _ (hγ i)
  obtain ⟨W,hW,he⟩ := exists_branches (γ:=γ) ha H.L
  refine ⟨W 1,hW.analytic ha (he.symm ▸ hr.mark) 1,?_⟩
  let g := fun i : I => (γ i).val
  have hc : Continuous g := continuous_subtype_val.comp γ.continuous
  have hs : ∀ᶠ t in 𝓝 s, ∀ z ∈ Set.range g, z ∈ H.D t := by
    apply (isCompact_range hc).eventually_forall_of_forall_eventually
    rintro _ ⟨i,rfl⟩
    exact hr.openAt _ (hγ i)
  filter_upwards [hs,hW] with t ht hw
  have hxt : H.x ∈ H.D t := ht _ ⟨0,(congrArg Subtype.val γ.source).trans hx.symm⟩
  have hyt : y.val ∈ H.D t := ht _ ⟨1,congrArg Subtype.val γ.target⟩
  let α : Path (⟨H.x,hxt⟩ : H.D t) (⟨y.val,hyt⟩ : H.D t) :=
    ⟨⟨fun i => ⟨g i,ht _ (mem_range_self i)⟩,hc.subtype_mk _⟩,
      Subtype.ext ((congrArg Subtype.val γ.source).trans hx.symm),
      Subtype.ext (show g 1 = y.val from congrArg Subtype.val γ.target)⟩
  refine ⟨⟨hxt,hyt,α,_,hw,congrFun he t,rfl⟩,?_⟩
  intro D ha b c δ hδ
  have hd : Along (LinearAt (H.coeff t)) δ (fun i => W i t) := by
    simpa only [Along,hδ,Data.coeff] using hw
  simpa only [he] using (linearTable ha).endpoint hd

theorem exists_path_branch {Γ : Subgroup (RationalChange r)} (hr : H.Regular s) (ht : ReturnLevel H Γ s)
    (hP : H.D s = P) (hx : H.x = x.val) (γ : Path x y) :
    ∃ U : E × ℂ → Mat r, Branch H U (s,y.val) ∧ ∀ᶠ t in 𝓝 s,
      ∀ (D : Set ℂ) (ha : AnalyticOnNhd ℂ (H.coeff t) D) (b c : D) (δ : Path b c),
        (∀ i, (δ i).val = (γ i).val) → (linearTable ha).transport.move δ (H.L t) = U (t,y.val) := by
  obtain ⟨M,hm,hh⟩ := exists_path_endpoint hr hP hx γ
  obtain ⟨U,ha,he,hU⟩ := hr.branch hh.self_of_nhds.1
  have hy : AnalyticAt ℂ (fun t : E => (t,y.val)) s := analyticAt_id.prod analyticAt_const
  have hd := hh.self_of_nhds.1.det hr.fibers.self_of_nhds.1 hr.det
  have hf : ∀ᶠ t in 𝓝 s, ∃ e : RationalChange r, U (t,y.val) = M t * e.l := by
    filter_upwards [hh,hr.fibers,ht,hy.continuousAt.eventually hU] with t hm hr ht hu
    obtain ⟨e,_,he⟩ := ht.change hr.1 hm.1 hu
    exact ⟨e,he⟩
  have hc := constant_ratio hm (ha.comp_of_eq hy rfl) hd hf
  refine ⟨U,⟨ha,hU⟩,?_⟩
  filter_upwards [hh,hc] with t hm hc D ha b c δ hδ
  change U (t,y.val) = M t * ((M s)⁻¹ * U (s,y.val)) at hc
  rw [he,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one] at hc
  exact (hm.2 D ha b c δ hδ).trans hc.symm

end
end ZilberPink.Fuchsian.TotalFamily
