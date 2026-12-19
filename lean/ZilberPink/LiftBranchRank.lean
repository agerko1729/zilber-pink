import ZilberPink.AnalyticCritical
import ZilberPink.LiftBranchOrder

/-!
# Rank deficiency in local embedding coordinates
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Set Filter Function Coordinates Module
open scoped Topology
noncomputable section

variable {d k l p : ℕ} {f : Vec d → Vec k} {x : Vec d}

def derivativeRank (f : Vec d → Vec k) (x : Vec d) :=
  finrank ℂ (fderiv ℂ f x).toLinearMap.range

theorem zerosAt_rank_lt (h : AnalyticAt ℂ f x) (p : ℕ) : ZerosAt {t | derivativeRank f t < p} x := by
  classical
  let A := fun t => LinearMap.toMatrix' (fderiv ℂ f t).toLinearMap
  have he (t) : (A t).rank = derivativeRank f t := by
    have h : (A t).mulVecLin = (fderiv ℂ f t).toLinearMap :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    change finrank ℂ (A t).mulVecLin.range = _
    rw [h]; rfl
  have hm (i j) : AnalyticAt ℂ (fun t => A t i j) x := by
    let v : Vec d := Pi.single j 1
    have hv : AnalyticAt ℂ (fun y => fderiv ℂ f y v) x :=
      ((ContinuousLinearMap.apply ℂ (Vec k) v).analyticAt _).comp h.fderiv
    exact analyticAt_pi_iff.mp hv i
  let G (b : (Fin p → Fin k) × (Fin p → Fin d)) (t : Vec d) := ((A t).submatrix b.1 b.2).det
  have hg (b) : AnalyticAt ℂ (G b) x := by
    unfold G
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun i _ => hm (b.1 (σ i)) (b.2 i)
  apply (ZerosAt.iInter (fun b => ZerosAt.zero (hg b))).congr
  refine .of_forall fun t => ?_
  simp only [mem_iInter,mem_setOf_eq,← he,← not_le,FlagRank.rank_iff_minor,not_exists,not_not,Prod.forall,G]

theorem eventually_rank_ge (ha : AnalyticAt ℂ f x) (h : p ≤ derivativeRank f x) :
    ∀ᶠ t in 𝓝 x, p ≤ derivativeRank f t := by
  obtain ⟨F,hF,he⟩ := zerosAt_rank_lt ha p
  have hn : ¬ ∀ g ∈ F, g x = 0 := mt he.self_of_nhds.mpr (not_lt.mpr h)
  push Not at hn
  obtain ⟨g,hg,hn⟩ := hn
  filter_upwards [he,(hF g hg).continuousAt.eventually_ne hn] with t he hn
  exact not_lt.mp fun h => hn (he.mp h _ hg)

theorem Full.rank_le (h : Full p f x) (ha : AnalyticAt ℂ f x) : derivativeRank f x ≤ p := by
  obtain ⟨t,ht,h⟩ := (h.and_eventually (eventually_rank_ge ha le_rfl)).exists
  exact h.trans_eq ht

theorem rank_comp_le {g : Vec k → Vec l} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    derivativeRank (g ∘ f) x ≤ derivativeRank g (f x) ∧ derivativeRank (g ∘ f) x ≤ derivativeRank f x := by
  unfold derivativeRank
  rw [fderiv_comp _ hg.differentiableAt hf.differentiableAt]
  refine ⟨Submodule.finrank_mono (LinearMap.range_comp_le_range _ _),?_⟩
  change finrank ℂ ((fderiv ℂ g (f x)).toLinearMap.comp (fderiv ℂ f x).toLinearMap).range ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end
end ZilberPink.ComplexGerms.LocalBranch

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

def BranchSmall (p : ℕ) (f : Vec d → DomainQuotient Γ D) (x : Vec d) : Prop :=
  ∀ {u k} (L : EmbeddingChart u k), f x ∈ L.region → derivativeRank (L.coord ∘ f) x < p

theorem branchSmall_iff (L : EmbeddingChart u k) (hx : f x ∈ L.region) (hf : BranchAnalytic f x) :
    BranchSmall p f x ↔ derivativeRank (L.coord ∘ f) x < p := by
  refine ⟨fun h => h L hx,fun h _ _ T ht => ?_⟩
  obtain ⟨g,hg,he⟩ := L.factor_vec hx (T.holomorphic _ ht)
  have h' : g ∘ (L.coord ∘ f) =ᶠ[𝓝 x] T.coord ∘ f := hf.1.eventually he
  have hr : derivativeRank (g ∘ (L.coord ∘ f)) x = derivativeRank (T.coord ∘ f) x := by
    unfold derivativeRank;rw [h'.fderiv_eq]
  rw [← hr]
  exact (rank_comp_le (hf.2 L hx) hg).2.trans_lt h

theorem zerosAt_branchSmall (L : EmbeddingChart u k) (hx : f x ∈ L.region)
    (hf : ∀ᶠ y in 𝓝 x, BranchAnalytic f y) : ComplexGerms.ZerosAt {y | BranchSmall p f y} x := by
  have ha := hf.self_of_nhds
  refine (zerosAt_rank_lt (ha.2 L hx) p).congr ?_
  filter_upwards [hf,ha.1.eventually (L.isOpen.mem_nhds hx)] with y hy hx
  exact (branchSmall_iff L hx hy).symm

end ZilberPink.Coordinates.DomainQuotient
