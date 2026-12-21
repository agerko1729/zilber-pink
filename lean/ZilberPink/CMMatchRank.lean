import ZilberPink.BKUHeckeClosed
import ZilberPink.ComparisonGraphLocal
import ZilberPink.PointRealizationRepresentation
import ZilberPink.CorrespondencePointCountable
import ZilberPink.PeriodExcessDrops

/-!
# Special enlargement of a germ of rational filtration matches

In a common marking the joint Hodge torus at a match is the
image of one torus under the rational block representation.
A countable cover of the plot by special subvarieties of bounded
orbit dimension then contains a single member covering the germ.
-/

namespace ZilberPink.Coordinates.ReturnLocus

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r d : ℕ}

private theorem plot_in_one {g : Vec d → B.X} (hg : B.M.Plot g)
    {S : Set (Subvariety B.X)} (hs : S.Countable)
    (hc : ∀ᶠ t in 𝓝 0, ∃ Y ∈ S, g t ∈ (Y : Set B.X)) :
    ∃ Y ∈ S, ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X) := by
  classical
  letI := hs.to_subtype
  obtain ⟨j,hj,ha⟩ := hg
  by_contra hn
  let f := B.M.chart j ∘ g
  have he (Y : S) : ∃ p : MvPolynomial (Fin B.n) ℂ,
      (∀ x ∈ (Y.val : Set B.X), B.M.rep x j ≠ 0 → MvPolynomial.eval (B.M.chart j x) p = 0) ∧
      ¬ ∀ᶠ t in 𝓝 0, MvPolynomial.eval (f t) p = 0 := by
    obtain ⟨C,hC,hY⟩ := (B.M.closed_iff _).mp Y.val.isClosed
    obtain ⟨E,hE⟩ := hC.1
    obtain ⟨F,hF⟩ : (Ideal.span E).FG := IsNoetherian.noetherian _
    have hh (x : B.X) (hx : B.M.rep x j ≠ 0) :
        x ∈ (Y.val : Set B.X) ↔ ∀ p ∈ F, MvPolynomial.eval (B.M.chart j x) p = 0 := by
      rw [hY,mem_preimage,B.M.cone_chart hx hC,hE]
      let K := RingHom.ker (MvPolynomial.eval (B.M.chart j x))
      change E ⊆ K ↔ (F : Set (MvPolynomial (Fin B.n) ℂ)) ⊆ K
      rw [←Ideal.span_le,←Ideal.span_le,hF]
    by_contra! h
    apply hn
    have ht : ∀ᶠ t in 𝓝 0, ∀ p ∈ F, MvPolynomial.eval (f t) p = 0 :=
      (eventually_all_finset F).mpr fun p hp => h p fun x hx h₀ => (hh x h₀).mp hx p hp
    exact ⟨Y.val,Y.property,(hj.and ht).mono fun t h => (hh _ h.1).mpr h.2⟩
  choose p hp hne using he
  let u (Y : S) (t : Vec d) := MvPolynomial.eval (f t) (p Y)
  have hu : ∀ᶠ t in 𝓝 0, ∀ Y, AnalyticAt ℂ (u Y) t :=
    ha.eventually_analyticAt.mono fun _ h Y => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp h) (p Y)
  have hv : ∀ᶠ t in 𝓝 0, ∃ Y, u Y t = 0 := by
    filter_upwards [hj,hc] with t ht h
    obtain ⟨Y,hY,hg⟩ := h
    exact ⟨⟨Y,hY⟩,hp ⟨Y,hY⟩ _ hg ht⟩
  obtain ⟨Y,hY⟩ := ComplexGerms.exists_eventually_eq_zero_of_countable u hu hv
  exact hne Y hY

variable (V : Variation B.M r) (x : B.X) (e : RationalChange r)

private theorem rank_of_match (u : (B.product B).X)
    (hu : u ∈ (V.productSum V rfl).patch ⟨x,x⟩) (hm : Match V x e u) :
    (V.productSum V rfl).pointOrbitRank u ≤ V.data.a (whole B.X) := by
  let C := B.product B
  let z : C.X := ⟨x,x⟩
  let W := V.pullback (B.M.regular_fst B.M)
  have hb := V.polarized x u.fst hu.2
  have hc := V.polarized x u.snd hu.1
  have he := e.piece_image_of_step hb hc (fun p => (columnSpace_mul ..).symm.trans (hm p))
  have h : W.ChartRepresentation (V.productSum V rfl) z z (fun T => HodgeSum.block (e.act T) T) u := by
    have hi : RegularHom (W.markedGroup z u) id :=
      (TensorExpr.standard (r:=r)).regularHom (W.markedGroup_rational hu.2)
    refine ⟨hu.2,hu,(e.regularHom_act _).sumMatrix hi,fun t _ => ?_⟩
    change HodgeSum.block (e.act (torusOperator V.weight V.label (V.H x u.fst) t))
      (torusOperator V.weight V.label (V.H x u.fst) t) =
      torusOperator V.weight (Fin.append V.label V.label) (HodgeSum.block (V.H x u.snd) (V.H x u.fst)) t
    rw [HodgeSum.torus_block _ _ _ hc.basis hb.basis,e.act_torusOperator hb.basis hc.basis he]
  exact (h.pointOrbitRank_le (A:=C)).trans ((V.domain_isGreatest (whole B.X)).2 ⟨u.fst,mem_univ _,rfl⟩)

theorem exists_special_of_match {g : Vec d → (B.product B).X}
    (hg : (B.product B).M.Plot g) (h₀ : g 0 ∈ (V.productSum V rfl).patch ⟨x,x⟩)
    (hm : ∀ᶠ t in 𝓝 0, Match V x e (g t)) :
    ∃ Y : Subvariety (B.product B).X, Y ∈ (V.productSum V rfl).data.special ∧
      (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X) ∧
      ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set (B.product B).X) := by
  let C := B.product B
  let U : Variation C.M (r+r) := V.productSum V rfl
  let S := {Y ∈ U.data.special | U.data.a Y ≤ V.data.a (whole B.X)}
  have hs : S.Countable := (U.countable_special_smooth C.smooth (U.closedTransported C.smooth)).mono
    (fun _ h => h.1)
  have hu := hg.eventually_of_near (U.openPatch _ _ h₀)
  have hb := U.data_bounds C.smooth
  have hc : ∀ᶠ t in 𝓝 0, ∃ Y ∈ S, g t ∈ (Y : Set C.X) := by
    filter_upwards [hu,hm] with t ht ht'
    obtain ⟨Y,hY,hle,he⟩ := Data.exists_special hb (ZilberPink.point (g t))
    refine ⟨Y,⟨hY,?_⟩,hle rfl⟩
    rw [←hb.domain_eq hle he.symm,Variation.domain_point]
    exact rank_of_match V x e (g t) ht ht'
  obtain ⟨Y,hY,hg'⟩ := plot_in_one (B:=C) hg hs hc
  exact ⟨Y,hY.1,hY.2,hg'⟩

end
end ZilberPink.Coordinates.ReturnLocus
