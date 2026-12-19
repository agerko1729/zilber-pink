import ZilberPink.ABOChart
import ZilberPink.SPSmooth

/-!
# Products of analytic boundary charts

The two distinguished affine coordinates equal one, also
over the divisors. A row and a column therefore detect
membership in the two models even at the boundary.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Metric Segre HodgeSum
noncomputable section

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T] [IrreducibleSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}

theorem tensor_mem_affinePiece_iff {u : Vec n} {v : Vec m} {i : Fin n} {j : Fin m}
    (hu : u i = 1) (hv : v j = 1) :
    tensor u v ∈ (M.segre N).affinePiece (index i j) (whole (M.Product N)) ↔
      u ∈ M.affinePiece i (whole X) ∧ v ∈ N.affinePiece j (whole T) := by
  constructor
  · rintro ⟨z,_,hz,he⟩
    obtain ⟨hi,hj⟩ := (M.segre_nonzero_iff N).mp hz
    refine ⟨⟨z.fst,mem_univ _,hi,?_⟩,⟨z.snd,mem_univ _,hj,?_⟩⟩
    · rw [← M.segre_chart_col N hj,he,col_tensor,hv,one_smul]
    rw [← M.segre_chart_row N hi,he,row_tensor,hu,one_smul]
  rintro ⟨⟨x,_,hx,rfl⟩,⟨y,_,hy,rfl⟩⟩
  exact ⟨⟨x,y⟩,mem_univ _,(M.segre_nonzero_iff N).mpr ⟨hx,hy⟩,M.segre_chart N _ _ _⟩

namespace BoundaryChart

variable (D : M.BoundaryChart) (E : N.BoundaryChart)

theorem normalized {p : Vec D.d} (hp : p ∈ D.U) {w : Vec D.k} (hw : w ∈ ball 0 1) :
    D.F (p,w) D.j = 1 := by
  have h : MvPolynomial.X D.j - 1 ∈ (M.chartPrime D.j (whole X) D.meets).asIdeal :=
    (M.mem_chartPrime _ _ D.meets _).mpr (fun y _ hy => by simp [chart,hy])
  simpa only [map_sub,MvPolynomial.eval_X,map_one,sub_eq_zero] using D.mem_locus hp hw _ h

private theorem norm_restrict_le {a b : ℕ} (f : Fin a → Fin b) (u : Vec b) : ‖u ∘ f‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => norm_le_pi_norm u (f i)

private theorem continuous_join (a b : ℕ) : Continuous (fun t : Vec a × Vec b => Fin.append t.1 t.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; fun_prop
  | right i => simp only [Fin.append_right]; fun_prop

private theorem append_closedBall {a b : ℕ} {u : Vec a} {v : Vec b} {R : ℝ}
    (hu : u ∈ closedBall 0 R) (hv : v ∈ closedBall 0 R) : Fin.append u v ∈ closedBall 0 R := by
  rw [mem_closedBall_zero_iff] at hu hv ⊢
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg u).trans hu)).mpr
  intro i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm u i).trans hu
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm v i).trans hv

private theorem analytic_product :
    AnalyticOnNhd ℂ (fun t : Vec (D.d+E.d) × Vec (D.k+E.k) =>
      tensor (D.F (left t.1,left t.2)) (E.F (right t.1,right t.2)))
      ((left ⁻¹' D.U ∩ right ⁻¹' E.U) ×ˢ ball 0 1) := by
  rintro t ⟨⟨hp,hq⟩,hw⟩
  have hu : left t.2 ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr ((norm_restrict_le _ _).trans_lt (mem_ball_zero_iff.mp hw))
  have hv : right t.2 ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr ((norm_restrict_le _ _).trans_lt (mem_ball_zero_iff.mp hw))
  have hl : AnalyticAt ℂ (fun t : Vec (D.d+E.d) × Vec (D.k+E.k) => (left t.1,left t.2)) t :=
    ((analyticAt_restrict _ _).comp analyticAt_fst).prod ((analyticAt_restrict _ _).comp analyticAt_snd)
  have hr : AnalyticAt ℂ (fun t : Vec (D.d+E.d) × Vec (D.k+E.k) => (right t.1,right t.2)) t :=
    ((analyticAt_restrict _ _).comp analyticAt_fst).prod ((analyticAt_restrict _ _).comp analyticAt_snd)
  have ha := (D.analytic (left t.1,left t.2) ⟨hp,hu⟩).comp_of_eq hl rfl
  have hb := (E.analytic (right t.1,right t.2) ⟨hq,hv⟩).comp_of_eq hr rfl
  exact analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha (finProdFinEquiv.symm i).1).mul
    (analyticAt_pi_iff.mp hb (finProdFinEquiv.symm i).2)

private theorem divisors_product :
    ∀ (p : Vec (D.d+E.d)), p ∈ left ⁻¹' D.U ∩ right ⁻¹' E.U → ∀ (w : Vec (D.k+E.k)), w ∈ ball 0 1 →
      (tensor (D.F (left p,left w)) (E.F (right p,right w)) ∈
        (M.segre N).affinePiece (index D.j E.j) (whole (M.Product N)) ↔ ∀ i, w i ≠ 0) := by
  rintro p ⟨hp,hq⟩ w hw
  have hu : left w ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr ((norm_restrict_le _ _).trans_lt (mem_ball_zero_iff.mp hw))
  have hv : right w ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr ((norm_restrict_le _ _).trans_lt (mem_ball_zero_iff.mp hw))
  rw [tensor_mem_affinePiece_iff (D.normalized hp hu) (E.normalized hq hv),D.divisors _ hp _ hu,E.divisors _ hq _ hv]
  exact ⟨fun h => Fin.addCases h.1 h.2,fun h => ⟨fun i => h _,fun i => h _⟩⟩

def product : (M.segre N).BoundaryChart where
  d := D.d + E.d
  k := D.k + E.k
  j := index D.j E.j
  U := left ⁻¹' D.U ∩ right ⁻¹' E.U
  open_U := by
    refine (D.open_U.preimage ?_).inter (E.open_U.preimage ?_)
    · exact continuous_iff_continuousAt.mpr fun t => (analyticAt_restrict _ t).continuousAt
    exact continuous_iff_continuousAt.mpr fun t => (analyticAt_restrict _ t).continuousAt
  convex_U := by
    intro x hx y hy a b ha hb he
    exact ⟨D.convex_U hx.1 hy.1 ha hb he,E.convex_U hx.2 hy.2 ha hb he⟩
  K := (fun t => Fin.append t.1 t.2) '' (D.K ×ˢ E.K)
  compact_K := (D.compact_K.prod E.compact_K).image (continuous_join _ _)
  subset_U := by
    rintro _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
    change left (Fin.append p q) ∈ D.U ∧ right (Fin.append p q) ∈ E.U
    rw [left_append,right_append]
    exact ⟨D.subset_U hp,E.subset_U hq⟩
  nonempty_K := (D.nonempty_K.prod E.nonempty_K).image _
  F := fun t => tensor (D.F (left t.1,left t.2)) (E.F (right t.1,right t.2))
  analytic := D.analytic_product E
  divisors := D.divisors_product E

theorem mem_product {x : M.Product N} (hx : x.fst ∈ D.covered) (hy : x.snd ∈ E.covered) :
    x ∈ (D.product E).covered := by
  obtain ⟨hi,p,hp,u,hu,he⟩ := hx
  obtain ⟨hj,q,hq,v,hv,hf⟩ := hy
  refine ⟨(M.segre_nonzero_iff N).mpr ⟨hi,hj⟩,Fin.append p q,⟨(p,q),⟨hp,hq⟩,rfl⟩,
    Fin.append u v,append_closedBall hu hv,?_⟩
  simp only [product,left_append,right_append,segre_chart,he,hf]

end BoundaryChart
end
end ZilberPink.Coordinates.ProjectiveModel
