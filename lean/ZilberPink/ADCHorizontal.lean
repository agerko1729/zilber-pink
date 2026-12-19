import ZilberPink.ADCGraph

/-!
# Graphs of horizontal comparisons

The local equations can be written after a finite ramified
cover of the punctured disk. No uniform degree is required.
-/

namespace ZilberPink

open Filter Coordinates Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Frobenius

theorem Energy.Hermitian.EndCover.meromorphicAt_of_powerDisk {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {p : ℂ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hm : 0 < m) (h : MeromorphicAt (f ∘ powerDisk p r m) 0) : MeromorphicAt f p := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,analyticAt_of_powerDisk hr hm ?_⟩
  have ha : AnalyticAt ℂ (fun z => ((r:ℂ) * Complex.I * z^(m-1))^N) 0 :=
    (analyticAt_const.mul (analyticAt_id.pow _)).pow _
  apply (ha.fun_smul hN).congr
  refine .of_forall fun z => ?_
  simp only [Function.comp_apply,sub_zero,← mul_smul,← mul_pow,powerDisk,add_sub_cancel_left]
  rw [mul_assoc ((r:ℂ)*Complex.I),← pow_succ,Nat.sub_add_cancel hm]

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {F : X → Mat d}

theorem MeromorphicEnds.clm {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : X → E} (h : M.MeromorphicEnds f) (L : E →L[ℂ] V) :
    M.MeromorphicEnds (L ∘ f) := by
  intro g hg hm
  obtain ⟨N,hN⟩ := h g hg hm
  refine ⟨N,((L.analyticAt _).comp hN).congr ?_⟩
  exact .of_forall fun z => L.map_smul _ _

theorem meromorphicEnds_of_horizontal
    (h : ∀ g : ℂ → X, (∀ t ∈ finiteEnd 0 1, M.HolomorphicCurveAt g t) → M.MeromorphicCurveAt g 0 →
      ∃ (r : ℝ) (m : ℕ) (A B : ℂ → Mat d), 0 < r ∧ 0 < m ∧
        Fuchsian.LogFrameAt A 0 ∧ Fuchsian.LogFrameAt B 0 ∧
        let H := F ∘ g ∘ powerDisk 0 r m
        ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt H (B z * H z - H z * A z) z) :
    M.MeromorphicEnds F := by
  intro g hg hm
  obtain ⟨r,m,A,B,hr,hm,ha,hb,he⟩ := h g hg hm
  exact meromorphicAt_of_powerDisk hr hm
    ((Fuchsian.powerBoundAt_of_logFrames ha hb he).meromorphicAt (he.mono fun _ he => he.differentiableAt))

theorem MeromorphicEnds.isClosed_entryGraph (hm : M.MeromorphicEnds F)
    (ha : ∀ x, M.GermAnalytic F x) (i j : Fin d) :
    IsClosed (M.scalarGraph fun x => F x i j) := by
  let L : Mat d →ₗ[ℂ] ℂ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact isClosed_scalarGraph (f := L.toContinuousLinearMap ∘ F)
    (fun x => (ha x).comp (L.toContinuousLinearMap.analyticAt _)) (hm.clm L.toContinuousLinearMap)

end Coordinates.ProjectiveModel
end ZilberPink
