import ZilberPink.ABMLift
import ZilberPink.ACBFlat

/-!
# A marked horizontal disk through a transported splitting
-/

namespace ZilberPink.Coordinates.Variation

open Set PathCover Metric PuncturedLine
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem exists_marked_motion (hs : M.Smooth) {f : ℂ → X}
    (hf : ∀ z ∈ ball 0 1, M.HolomorphicCurveAt f z) {x y w : X} (γ : Path (M.point y) (M.point x))
    {t : ℂ} (ht : t ∈ ball 0 1) (hy : f 0 = y) (hw : f t = w) :
    ∃ (δ : Path (M.point w) (M.point x)) (H : ℂ → Mat r),
      H 0 = (V.transportedFrame γ).val ∧ H t = (V.transportedFrame δ).val ∧
        ∀ z ∈ ball 0 1, HorizontalAt V.weight V.label (V.Q x) H z := by
  classical
  subst y
  subst w
  let U := ball (0:ℂ) 1
  have h₀ : (0:ℂ) ∈ U := mem_ball_self zero_lt_one
  let c : U := ⟨0,h₀⟩
  let q : Total (M.point x) := ⟨M.point (f 0),.mk γ.symm⟩
  letI : ContractibleSpace U := (convex_ball _ _).contractibleSpace ⟨0,h₀⟩
  letI : LocPathConnectedSpace U := isOpen_ball.locPathConnectedSpace
  have hc : ContinuousOn (M.point ∘ f) U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  let F : C(U,M.Points) := ⟨U.restrict (M.point ∘ f),continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨G,⟨hG,he⟩,_⟩ := (TraceBound.base_covering hs _).existsUnique_continuousMap_lifts F c q rfl
  let L := fun z => if hz : z ∈ U then G ⟨z,hz⟩ else q
  have hl (z : ℂ) (hz : z ∈ U) : L z = G ⟨z,hz⟩ := dif_pos hz
  have hL : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_restrict,show U.restrict L = G from funext fun z => hl z z.2]
    exact G.continuous
  let A := fun z => V.backChange (L z)
  have hflat (z) (hz : z ∈ U) : V.FlatAt x f A z := by
    apply V.flatAt_of_lift (hL.continuousAt (isOpen_ball.mem_nhds hz))
    filter_upwards [isOpen_ball.eventually_mem hz] with u hu
    exact ⟨(congrArg Total.proj (hl u hu)).trans (congrFun he _),rfl⟩
  have hA : A 0 = V.transportChange γ := by
    change V.backChange (L 0) = _
    rw [show L 0 = q from (hl 0 h₀).trans hG,backChange]
    change (V.arcChange (Homeomorph.refl M.Points) (.mk γ.symm))⁻¹ = _
    rw [arcChange_mk]
    change (V.transportChange γ.symm)⁻¹ = _
    rw [transportChange_symm,inv_inv]
  obtain ⟨δ,hδ⟩ := (hflat t ht).1
  refine ⟨δ,V.flatFrame f A,?_,?_,fun z hz => V.horizontalAt_of_flatAt (hflat z hz) (hf z hz)⟩
  · rw [flatFrame,hA]; rfl
  rw [flatFrame,← hδ]; rfl

end
end ZilberPink.Coordinates.Variation
