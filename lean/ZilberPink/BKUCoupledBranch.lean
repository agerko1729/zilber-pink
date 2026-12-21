import ZilberPink.BKUDualBranch
import ZilberPink.BKUAnchorSpreadOpen
import ZilberPink.GOCoordinates

/-!
# Choosing the second parameter in a classically dense set
-/

namespace ZilberPink.Coordinates.DualLie

open AffineLine Set Function Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ}

private theorem continuousAt_plane {c : ℂ → Plane P Q} {z : ℂ}
    (h₁ : ContinuousAt (fun t => coord (c t).fst) z) (h₂ : ContinuousAt (fun t => coord (c t).snd) z) :
    ContinuousAt (((model P).segre (model Q)).point ∘ c) z := by
  let M := (model P).segre (model Q)
  let j : Fin (2*2) := Segre.index 0 0
  have hj (x : Plane P Q) : M.rep x j = 1 := by
    rw [show M.rep x j = (model P).rep x.fst 0 * (model Q).rep x.snd 0 from
      (model P).segre_rep_index (model Q) x 0 0]
    simp [model]
  have hne (x : Plane P Q) : M.rep x j ≠ 0 := by rw [hj];exact one_ne_zero
  have ha : ContinuousAt (M.chart j ∘ c) z := by
    refine continuousAt_pi.mpr fun k => ?_
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Function.comp_apply,ProjectiveModel.chart,hj,div_one]
    change ContinuousAt (fun t => ((model P).segre (model Q)).rep (c t) (Segre.index a b)) z
    simp only [ProjectiveModel.segre_rep_index]
    apply ContinuousAt.mul
    · fin_cases a
      · exact continuousAt_const
      exact h₁
    fin_cases b
    · exact continuousAt_const
    exact h₂
  intro U hU
  obtain ⟨W,hW,h⟩ := ((M.eventually_point_iff (c z) (· ∈ U)).mp hU).in_chart (hne (c z))
  exact (ha.eventually hW).mono fun t ht => h _ (hne (c t)) ht

variable {Y : Subvariety (Plane P Q)}

theorem branch_of_frequently (h₁ : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P))
    (h₂ : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q))
    {D : Set (Plane P Q)} (hD : IsClosed D) (hn : ¬ (Y : Set (Plane P Q)) ⊆ D)
    {H : ℂ → Prop} (hH : ∀ v : Space Q, ∃ᶠ t in 𝓝 (coord v), H t) :
    ∃ (S : SmoothPiece ((ClosedFamily.plane P).product (ClosedFamily.plane Q)) Y)
      (u : S.B.X) (c : ℂ → S.B.X), H (coord (S.val u).snd) ∧ S.val u ∉ D ∧
      c (coord (S.val u).snd) = u ∧ ContinuousAt (S.B.M.point ∘ c) (coord (S.val u).snd) ∧
      AnalyticAt ℂ (fun t => coord (S.val (c t)).fst) (coord (S.val u).snd) ∧
      deriv (fun t => coord (S.val (c t)).fst) (coord (S.val u).snd) ≠ 0 ∧
      ∀ᶠ t in 𝓝 (coord (S.val u).snd), coord (S.val (c t)).snd = t := by
  let B := (ClosedFamily.plane P).product (ClosedFamily.plane Q)
  let S := AnchorSpread.piece B Y
  obtain ⟨u,c,hu,h₀,hc,ha,hd,hg⟩ := branch S h₁ h₂ hD hn
  let y := (S.val u).snd
  have hD' : ∀ᶠ t in 𝓝 (coord y), S.val (c t) ∉ D := by
    have k := S.regular.continuous.comp S.B.M.continuous_value
    have he : S.val (S.B.M.value ((S.B.M.point ∘ c) (coord y))) ∉ D := by
      change S.val (c (coord (S.val u).snd)) ∉ D
      rwa [h₀]
    exact (k.continuousAt.comp hc).eventually (hD.isOpen_compl.mem_nhds he)
  obtain ⟨z,hz,⟨⟨hu',ha'⟩,hd'⟩,hg'⟩ := ((hH y).and_eventually
    (((hD'.and ha.eventually_analyticAt).and (ha.deriv.continuousAt.eventually_ne hd)).and
      (eventually_eventually_nhds.mpr hg))).exists
  refine ⟨S,c z,c,?_⟩
  rw [hg'.self_of_nhds]
  refine ⟨hz,hu',rfl,?_,ha',hd',hg'⟩
  apply (AnchorSpread.same B Y).isEmbedding_points.isInducing.continuousAt_iff.mpr
  exact continuousAt_plane (c:=S.val ∘ c) ha'.continuousAt (continuousAt_id.congr_of_eventuallyEq hg')

end
end ZilberPink.Coordinates.DualLie
