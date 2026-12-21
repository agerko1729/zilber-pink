import ZilberPink.CMGenericArithmetic
import ZilberPink.BKUReturnProductRank
import ZilberPink.AffinePowerPeriod

/-!
# Submersive period charts and external products

The required period rank is the dimension of the generic Hodge
domain. The source may have higher dimension. In an external
product the two parameter spaces vary independently.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Function
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {x : B.X}

/-- A local period chart of rank equal to the generic orbit dimension. -/
def SubmersivePeriodAt (x : B.X) : Prop :=
  ∃ (d : ℕ) (L : B.M.ImmersedPlot (whole B.X) x d) (F : Vec d → Mat r),
    HorizontalFrame V.label (V.H x ∘ L.g) F ∧ (flagRank V.label F : ℤ) = V.data.a (whole B.X)

theorem submersivePeriodAt_of_fullPeriodAt (h : V.FullPeriodAt x) : V.SubmersivePeriodAt x := by
  obtain ⟨d,L,F,hF,hr,ha⟩ := h
  exact ⟨d,L,F,hF,by rw [hr,ha]⟩

/-- It suffices that a single plot in any marking attain the domain rank. -/
theorem submersivePeriodAt_of_plot {d : ℕ} {g : Vec d → B.X} {i : B.X} {F : Vec d → Mat r}
    (hg : B.M.Plot g) (hi : g 0 ∈ V.patch i) (hF : HorizontalFrame V.label (V.H i ∘ g) F)
    (hr : V.data.a (whole B.X) ≤ flagRank V.label F) : V.SubmersivePeriodAt (g 0) := by
  obtain ⟨L⟩ := B.smooth.2.immersedPlot (g 0)
  have hx : L.g 0 ∈ V.patch (g 0) := L.center.symm ▸ V.covers _
  obtain ⟨A,hA⟩ := V.transversality (g 0) _ _ L.plot (L.plot.eventually_of_near (V.openPatch _ _ hx))
  have ht := V.flagRank_le_local L.toLocalPlot hg (Eventually.of_forall fun _ => mem_univ _) (V.covers _) hi hA hF
  have hh := (V.flagRank_le_period L.plot L.lands hx hA).trans (V.period_le_domain _)
  exact ⟨_,L,A,hA,le_antisymm hh (hr.trans (Int.ofNat_le.mpr ht))⟩

theorem near_submersivePeriodAt (h : V.SubmersivePeriodAt x) : B.M.Near x V.SubmersivePeriodAt := by
  obtain ⟨d,L,F,hF,hr⟩ := h
  apply L.toLocalPlot.near_of_eventually
  filter_upwards [V.eventually_marked_local_plot L.toLocalPlot (V.covers x) hF,
    eventually_flagRank_le V.label hF.analytic hF.flags.self_of_nhds.1] with t ht hk
  let g := fun u => L.g (t+u)
  have h₀ : g 0 = L.g t := by simp [g]
  have hi : g 0 ∈ V.patch x := h₀.symm ▸ ht.2.2.1
  exact h₀ ▸ V.submersivePeriodAt_of_plot (g:=g) ht.1 hi ht.2.2.2 (hr.ge.trans (Int.ofNat_le.mpr hk))

theorem isOpen_submersivePeriodAt : IsOpen {y : B.M.Points | V.SubmersivePeriodAt (B.M.value y)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact (B.M.eventually_point_iff (B.M.value y) _).mpr (V.near_submersivePeriodAt hy)

theorem dense_submersivePeriodAt (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    Dense {t : B.M.Points | V.SubmersivePeriodAt (B.M.value t)} := by
  refine (V.dense_regularCM h).mono ?_
  intro y hy
  let x := B.M.value y
  obtain ⟨L⟩ := B.smooth.2.immersedPlot x
  have hx : L.g 0 ∈ V.patch x := L.center.symm ▸ V.covers _
  obtain ⟨F,hF⟩ := V.transversality x _ _ L.plot (L.plot.eventually_of_near (V.openPatch _ _ hx))
  exact ⟨_,L,F,hF,(hy.2 _ L.toLocalPlot x (V.covers x) F hF).trans (le_antisymm (V.period_le_domain _) h)⟩

open HodgeSum Module

/-- Independent parameter directions give the sum of the two flag ranks.
The kernels can be compared directly, even when the maps have fibers. -/
private theorem rank_block {s d e k : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {H F : Vec d → Mat r} {K G : Vec e → Mat s}
    (hF : HorizontalFrame a H F) (hG : HorizontalFrame b K G)
    (L : Vec k →L[ℂ] Vec d) (R : Vec k →L[ℂ] Vec e)
    (hs : ∀ u v, ∃ t, L t = u ∧ R t = v) :
    flagRank (Fin.append b a) (fun t => block ((G ∘ R) t) ((F ∘ L) t)) =
      flagRank a F + flagRank b G := by
  let D := flagDerivative a F
  let E := flagDerivative b G
  let T := (D.rangeRestrict.comp L.toLinearMap).prod (E.rangeRestrict.comp R.toLinearMap)
  have hT : Surjective T := by
    rintro ⟨⟨_,u,rfl⟩,⟨_,v,rfl⟩⟩
    obtain ⟨t,h,h'⟩ := hs u v
    exact ⟨t,Prod.ext (Subtype.ext (congrArg D h)) (Subtype.ext (congrArg E h'))⟩
  let A := fun t => block ((G ∘ R) t) ((F ∘ L) t)
  have hA := (hG.comp_linear R).block (hF.comp_linear L)
  let S := flagDerivative (Fin.append b a) A
  have he : S.ker = T.ker := by
    ext t
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change flagDerivative (Fin.append b a) A t = 0 ↔ _
    rw [flagDerivative_eq_zero_iff hA.flags.self_of_nhds.1,flagKernel_block,mem_inter_iff,
      mem_flagKernel_comp_linear R hG.analytic,mem_flagKernel_comp_linear L hF.analytic,
      ←flagDerivative_eq_zero_iff hG.flags.self_of_nhds.1,←flagDerivative_eq_zero_iff hF.flags.self_of_nhds.1]
    exact ⟨fun h => Prod.ext (Subtype.ext h.2) (Subtype.ext h.1),
      fun h => ⟨congrArg (fun x => x.2.val) h,congrArg (fun x => x.1.val) h⟩⟩
  have ht := S.finrank_range_add_finrank_ker
  rw [he] at ht
  have hr := Nat.add_right_cancel (ht.trans T.finrank_range_add_finrank_ker.symm)
  rw [LinearMap.range_eq_top.mpr hT,finrank_top,finrank_prod] at hr
  exact hr

section Product

variable {A : ModelObj} {s : ℕ} (U : Variation A.M r) (W : Variation B.M s) (hw : W.weight = U.weight)

/-- External products preserve submersivity at independently chosen points. -/
theorem productSum_submersivePeriodAt {x : A.X} {y : B.X}
    (hx : U.SubmersivePeriodAt x) (hy : W.SubmersivePeriodAt y) :
    (U.productSum W hw).SubmersivePeriodAt (B:=A.product B) ⟨x,y⟩ := by
  obtain ⟨d,P,F,hF,hr⟩ := hx
  obtain ⟨e,Q,G,hG,hs⟩ := hy
  let J : Variation (A.product B).M (s+r) := U.productSum W hw
  let L : Vec (d+e) →L[ℂ] Vec d := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd e i)
  let R : Vec (d+e) →L[ℂ] Vec e := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd d i)
  let f : Vec (d+e) → (A.product B).X := fun t => ⟨P.g (L t),Q.g (R t)⟩
  have hc : f 0 = ⟨x,y⟩ := by simp only [f,map_zero,P.center,Q.center]
  have hf : (A.product B).M.Plot f := by
    obtain ⟨i,hi,hp⟩ := P.plot.comp_linear L
    obtain ⟨j,hj,hq⟩ := Q.plot.comp_linear R
    refine ⟨Segre.index i j,(hi.and hj).mono fun _ h => (A.M.segre_nonzero_iff B.M).mpr h,?_⟩
    exact (Segre.analyticAt_tensor hp hq).congr (.of_forall fun t => (A.M.segre_chart B.M (f t) i j).symm)
  let H := fun t => block ((G ∘ R) t) ((F ∘ L) t)
  have hH : HorizontalFrame J.label (J.H ⟨x,y⟩ ∘ f) H := (hG.comp_linear R).block (hF.comp_linear L)
  have he : flagRank J.label H = flagRank U.label F + flagRank W.label G :=
    rank_block hF hG L R fun u v => ⟨Fin.append u v,left_append u v,right_append u v⟩
  have hb := U.productSum_domain_le W hw (A.M.productVariety B.M (whole A.X) (whole B.X))
  rw [product_image_fst,product_image_snd,A.M.productVariety_whole B.M] at hb
  have hk : J.data.a (whole (A.product B).X) ≤ flagRank J.label H := by
    rw [he,Nat.cast_add,hr,hs]
    exact hb
  have hi : f 0 ∈ J.patch ⟨x,y⟩ := hc.symm ▸ J.covers _
  exact hc ▸ J.submersivePeriodAt_of_plot hf hi hH hk

end Product

end
end ZilberPink.Coordinates.Variation
