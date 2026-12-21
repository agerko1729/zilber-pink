import ZilberPink.BKUCoupledComparison
import ZilberPink.BKUCoupledBranch
import ZilberPink.BKUCoupledStationary

/-! A disk germ with nonstationary comparison on the shared summands. -/

namespace ZilberPink.Coordinates.Variation
open AffineLine PlaneVariation Fuchsian Set Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)
    (hw : W.weight = V.weight) {x : Space P} {y : Space Q}
    (D : V.MonodromySplit (smooth P) x) (E : W.MonodromySplit (smooth Q) y)

variable {Y : Subvariety ((model P).Product (model Q))}
    (h₁ : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P))
    (h₂ : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q))
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _))

include h₁ h₂ hr in
theorem coupled_line {B : ℂ → Mat E.s} (Z : Realization E.moving.variation B)
    (hz : FlatForm.Adapted Z (fun _ => 1))
    (q : MvPolynomial (Fin 2) ℂ)
    (hq : ∃ t ∈ (Y : Set ((model P).Product (model Q))), MvPolynomial.eval ![coord t.fst,coord t.snd] q ≠ 0) :
    ∃ (u : Space P) (v : Space Q) (g : ℂ → ℂ)
      (L : Matrix (Fin E.s) (Fin D.s) ℂ) (R : Matrix (Fin D.s) (Fin E.s) ℂ),
      MvPolynomial.eval ![coord u,coord v] q ≠ 0 ∧ AnalyticAt ℂ g (coord v) ∧
      g (coord v) = coord u ∧ deriv g (coord v) ≠ 0 ∧
      (L*R)*(L*R) = L*R ∧ (∀ T ∈ E.moving.variation.genericGroup v, Commute (L*R) T) ∧
      (V.productSum W hw).data.a (whole _) - (V.productSum W hw).data.a Y ≤
        CurveSymmetry.supportRank E.moving.variation v (L*R) ∧
      Z.projected v (L*R) (coord v) ∉ parabolicSpace E.moving.variation.label 1 ∧
      ∀ᶠ t in 𝓝 (coord v), g t ∉ P ∧ t ∉ Q ∧
        (⟨line P (g t),line Q t⟩ : (model P).Product (model Q)) ∈ (Y : Set _) ∧
        CoupledLie.Comparison (A:=ClosedFamily.plane P) (B:=ClosedFamily.plane Q)
          D.moving.variation E.moving.variation u v L R (line P (g t)) (line Q t) := by
  let A := ClosedFamily.plane P
  let F := ClosedFamily.plane Q
  obtain ⟨S,u,c,hreg,hu,h₀,hc,ha,hd,hc'⟩ := DualLie.branch_of_frequently h₁ h₂
    (DualLie.closed_zeros P Q q) (not_subset.mpr hq) Z.frequently_regularVelocity
  obtain ⟨L,R,hi,hQ,hG,hrk,hT⟩ := coupled_comparison (A:=A) (B:=F) V W hw D E h₁ h₂ hr S u
  let a := (S.val u).fst
  let b := (S.val u).snd
  let g := fun t => coord (S.val (c t)).fst
  have hg : g (coord b) = coord a := congrArg (fun z => coord (S.val z).fst) h₀
  have hpos : 0 < CurveSymmetry.supportRank E.moving.variation b (L*R) := (sub_pos.mpr hr).trans_le hrk
  have hn := Z.eventually_supported_nonstationary hz E.fullLie b (L*R) hi hG hpos
  have hv := hreg (L*R) hQ
  rw [line_coord] at hv
  refine ⟨a,b,g,L,R,hu,ha,hg,hd,hi,hG,hrk,hv hn,?_⟩
  have hh : Tendsto (S.B.M.point ∘ c) (𝓝 (coord b)) (𝓝 (S.B.M.point u)) := by
    simpa only [Function.comp_apply,h₀] using hc.tendsto
  have huv : ∀ᶠ w in 𝓝 (S.B.M.point u),
      CoupledLie.Comparison (A:=A) (B:=F) D.moving.variation E.moving.variation a b L R
        (S.val (S.B.M.value w)).fst (S.val (S.B.M.value w)).snd :=
    (S.B.M.eventually_point_iff _ _).mpr hT
  filter_upwards [hh.eventually huv,hc'] with t ht he
  have hf : line P (g t) = (S.val (c t)).fst := line_coord _
  have hk : line Q t = (S.val (c t)).snd := (congrArg (line Q) he).symm.trans (line_coord _)
  have hmem := (S.range_val.subset (mem_range_self (c t))).2
  rw [hf,hk]
  exact ⟨coord_notMem _,he ▸ coord_notMem _,hmem,ht⟩

end
end ZilberPink.Coordinates.Variation
