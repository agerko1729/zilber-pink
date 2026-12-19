import ZilberPink.LiftBranchRank
import ZilberPink.BranchSource

/-!
# The rank bound for an arbitrary analytic source
-/

namespace ZilberPink.Coordinates.DomainQuotient.BranchMap

open ComplexGerms.LocalBranch Set Filter Function Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d r k p : ℕ} {M : ProjectiveModel X n}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    (P : BranchMap M Γ D p) {f : Vec d → X} {t : Vec d} {U : Set (Vec d)}

omit [IrreducibleSpace X] in
theorem branchAnalytic (hf : M.AnalyticSource f t) : BranchAnalytic (P.val ∘ f) t := by
  refine ⟨P.continuous.continuousAt.comp hf.continuousAt,fun L hL => ?_⟩
  let g := fun v => t+v
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.fun_add analyticAt_id
  have h₀ : g 0 = t := add_zero _
  have h := (P.germ L (x := (f ∘ g) 0) (by rwa [comp_apply,h₀])).plot (hf g hg h₀)
  have hv : AnalyticAt ℂ (fun v : Vec d => v-t) t := analyticAt_id.fun_sub analyticAt_const
  simpa only [comp_def,g,add_sub_cancel,coord] using h.comp_of_eq hv (sub_self _)

theorem rank_le_of_source (hs : M.Smooth) (hf : M.AnalyticSource f t) {u : DomainQuotient Γ D}
    (L : EmbeddingChart u k) (hL : P.val (f t) ∈ L.region) : derivativeRank (P.coord L ∘ f) t ≤ p := by
  let g := fun v => f (t+v)
  have hg : M.Plot g := hf _ (analyticAt_const.fun_add analyticAt_id) (add_zero _)
  have h₀ : g 0 = f t := congrArg f (add_zero t)
  obtain ⟨A⟩ := hs.2.exists_local_plot (g 0)
  obtain ⟨_,ha,he⟩ := A.factor hg (.of_forall fun _ => mem_univ _)
  let q := A.q ∘ M.chart A.j ∘ g
  let F := P.coord L ∘ A.g
  have hq : AnalyticAt ℂ q 0 := A.analytic.comp_of_eq ha rfl
  have hq₀ : q 0 = 0 := A.origin
  have hx : P.val (g 0) ∈ L.region := h₀.symm ▸ hL
  have hF : AnalyticAt ℂ F 0 := (A.center.symm ▸ P.germ L hx).plot A.plot
  have he' : P.coord L ∘ g =ᶠ[𝓝 0] F ∘ q := he.mono fun _ h => congrArg (P.coord L) h
  have hd : derivativeRank (P.coord L ∘ f) t = derivativeRank (F ∘ q) 0 := by
    have heq := he'.fderiv_eq (𝕜 := ℂ)
    change fderiv ℂ (fun v => (P.coord L ∘ f) (t+v)) 0 = _ at heq
    rw [fderiv_comp_add_left,add_zero] at heq
    unfold derivativeRank
    rw [heq]
  have hh := (rank_comp_le hq (hq₀.symm ▸ hF)).1
  rw [hq₀,← hd] at hh
  exact hh.trans ((P.full L hx A).rank_le hF)

end ZilberPink.Coordinates.DomainQuotient.BranchMap
