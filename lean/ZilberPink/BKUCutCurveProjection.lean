import ZilberPink.SpreadOpen
import ZilberPink.PeriodExcessRows
import ZilberPink.TupleSpecialization

/-!
# Affine coordinates transverse to a divisor

Near a regular point of a divisor, discard one of the ambient
coordinates while retaining local coordinates on the divisor.
-/

namespace ZilberPink.Coordinates.CutCurve

open Function Filter Set ProjectiveModel
open scoped Topology
noncomputable section

private theorem omit_one {d : ℕ} (q : Fin d → Fin (d+1)) (hq : Injective q) :
    ∃ i, ∀ k, k = i ∨ ∃ l, q l = k := by
  classical
  let S := Finset.univ.image q
  have hs : S.card = d := by rw [Finset.card_image_of_injective _ hq, Finset.card_fin]
  have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hs]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨i, fun k => ?_⟩
  by_cases hk : k ∈ S
  · obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hk
    exact .inr ⟨l,hl⟩
  exact .inl (Finset.mem_singleton.mp (hi ▸ Finset.mem_compl.mpr hk))

private theorem select_rows {d : ℕ} {g : Vec d → Vec (d+1)} (ha : AnalyticAt ℂ g 0)
    (hg : Injective (fderiv ℂ g 0)) :
    ∃ (q : Fin d → Fin (d+1)) (i : Fin (d+1)) (U : Set (Vec d)),
      (∀ k, k = i ∨ ∃ l, q l = k) ∧ U ∈ 𝓝 0 ∧ InjOn (fun t => g t ∘ q) U := by
  obtain ⟨q,hq⟩ := PeriodExcess.exists_select (fderiv ℂ g 0).toLinearMap hg
  let F := (PeriodExcess.select q).comp (fderiv ℂ g 0)
  have hf : Injective F := hq
  have hs : Surjective F := LinearMap.surjective_of_injective (f:=F.toLinearMap) hf
  have hi : Injective q := by
    intro a b he
    obtain ⟨v,hv⟩ := hs (fun k => (k.val : ℂ))
    have h : F v a = F v b := congrArg (fderiv ℂ g 0 v) he
    rw [hv] at h
    exact Fin.ext (Nat.cast_injective h)
  obtain ⟨i,hi⟩ := omit_one q hi
  let f := PeriodExcess.select q ∘ g
  have ha' : AnalyticAt ℂ f 0 := ((PeriodExcess.select q).analyticAt _).comp ha
  have hd : fderiv ℂ f 0 = F :=
    ((PeriodExcess.select q).hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt).fderiv
  obtain ⟨π,U,hU,he⟩ := exists_injective_projection ha' (hd.symm ▸ hf)
  exact ⟨q,i,U,hi,hU,fun _ ht _ hu eq => he ht hu (congrArg π eq)⟩

variable {B : ModelObj} {Y : Subvariety B.X} {x : B.X} {d : ℕ}

theorem transverse_coordinates (hs : B.M.SmoothOfDim (d+1))
    (P : B.M.ImmersedPlot Y x d) :
    ∃ (j : Fin B.n) (q : Fin d → Fin B.n) (i : Fin B.n),
      x ∈ B.M.coordinateTest Y j q ∧ x ∈ B.M.coordinateTest univ j (Fin.cons i q) := by
  obtain ⟨j,hj,k,s,ha,_,hn⟩ := hs x
  let w := B.M.chart j ∘ P.g
  let g := PeriodExcess.select k ∘ w
  have hw : AnalyticAt ℂ w 0 := P.plot.analytic_chart (by rwa [P.center])
  have hg : AnalyticAt ℂ g 0 := ((PeriodExcess.select k).analyticAt _).comp hw
  have ha' : AnalyticAt ℂ s (g 0) := by
    change AnalyticAt ℂ s (B.M.chart j (P.g 0) ∘ k)
    rwa [P.center]
  have he : s ∘ g =ᶠ[𝓝 0] w :=
    (P.plot.eventually_of_near (P.center.symm ▸ hn)).mono fun _ h => h.2
  have hi : Injective (fderiv ℂ g 0) := by
    have h : Injective (fderiv ℂ w 0) := P.injective_chart hj
    rw [← he.fderiv_eq, fderiv_comp _ ha'.differentiableAt hg.differentiableAt] at h
    exact fun _ _ eq => h (congrArg (fderiv ℂ s (g 0)) eq)
  obtain ⟨q,i,U,hq,hU,hi⟩ := select_rows hg hi
  refine ⟨j,k ∘ q,k i,⟨hj,?_⟩,hj,?_⟩
  · have hnear : B.M.Near x (fun y => P.q (B.M.chart P.j y) ∈ U) := by
      refine ⟨P.j,by simpa [P.center] using P.chart.self_of_nhds,P.q ⁻¹' U,?_,fun _ _ h => h⟩
      exact P.analytic.continuousAt.tendsto.eventually (P.origin.symm ▸ hU)
    obtain ⟨A,hA,hV⟩ := (P.recovers.and hnear).in_chart hj
    refine (B.M.notMem_collisionClosure_iff Y.isClosed.isLocallyClosed x hj).mpr ⟨A,hA,?_⟩
    rintro z ⟨hy,hz,hyj,hzj,eq,ne⟩ ht hu
    obtain ⟨hy',hyU⟩ := hV _ hyj ht
    obtain ⟨hz',hzU⟩ := hV _ hzj hu
    have e := (hy' hy).2
    have f := (hz' hz).2
    apply ne
    rw [← e, ← f]
    apply congrArg P.g
    apply hi hyU hzU
    change B.M.chart j (P.g _) ∘ (k ∘ q) = B.M.chart j (P.g _) ∘ (k ∘ q)
    rwa [e,f]
  obtain ⟨A,hA,hV⟩ := hn.in_chart hj
  refine (B.M.notMem_collisionClosure_iff isClosed_univ.isLocallyClosed x hj).mpr ⟨A,hA,?_⟩
  rintro z ⟨_,_,hyj,hzj,eq,ne⟩ ht hu
  apply ne
  apply B.M.eq_of_chart_eq hyj hzj
  rw [← (hV _ hyj ht).2, ← (hV _ hzj hu).2]
  apply congrArg s
  funext b
  rcases hq b with rfl | ⟨c,rfl⟩
  · exact congrFun eq 0
  · exact congrFun eq c.succ

/-- The retained coordinates can be chosen algebraic at an
intersection outside any prescribed proper closed subset. -/
theorem exists_algebraic_projection (hd : sdim Y + 1 = sdim (whole B.X))
    {D : Set B.X} (hD : IsClosed D) (hn : ¬ (Y : Set B.X) ⊆ D) :
    ∃ (j : Fin B.n) (q : Fin (Order.height Y).toNat → Fin B.n) (i : Fin B.n) (x : B.X),
      x ∈ (Y : Set B.X) ∧ x ∉ D ∧ x ∈ B.M.coordinateTest Y j q ∧
      x ∈ B.M.coordinateTest univ j (Fin.cons i q) ∧
      ∀ l, IsAlgebraic ℚ (B.M.chart j x (q l)) := by
  have he : (Order.height (whole B.X)).toNat = (Order.height Y).toNat + 1 := by
    unfold sdim at hd
    omega
  obtain ⟨E,hE,hne,hreg⟩ := B.M.generic_immersedPlot_on Y
  obtain ⟨u,hu,huD,huE⟩ := Y.isIrreducible.2 _ _ hD.isOpen_compl hE.isOpen_compl
    (not_subset.mp hn) (not_subset.mp hne)
  obtain ⟨P⟩ := hreg u hu huE
  obtain ⟨j,q,i,hq,hi⟩ := transverse_coordinates (he ▸ B.smooth.2) P
  let U := Dᶜ ∩ B.M.coordinateTest Y j q ∩ B.M.coordinateTest univ j (Fin.cons i q)
  have ho : IsOpen U := (hD.isOpen_compl.inter (B.M.isOpen_coordinateTest _ _ _)).inter
    (B.M.isOpen_coordinateTest _ _ _)
  let y : ↥(U ∩ (Y : Set B.X)) := ⟨u,⟨⟨huD,hq⟩,hi⟩,hu⟩
  obtain ⟨_,s,_,ht,_⟩ := B.M.section_of_coordinateTest ho y rfl hq
  obtain ⟨t,⟨ha,_⟩,ht,x,_,hx⟩ :=
    ((mem_closure_iff_frequently.mp (Specialization.algebraic_dense (B.M.chart j u ∘ q))).and_eventually ht).exists
  refine ⟨j,q,i,x.val,x.property.2,x.property.1.1.1,x.property.1.1.2,x.property.1.2,fun l => ?_⟩
  change B.M.chart j x.val = s t at hx
  rw [hx]
  change IsAlgebraic ℚ ((s t ∘ q) l)
  rw [ht]
  exact ha l

end
end ZilberPink.Coordinates.CutCurve
