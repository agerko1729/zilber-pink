import ZilberPink.BoundaryPositivityEnd

/-! With zero logarithm the value at the puncture is polarized, and no
intersection-rank test is needed on nearby parameters. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter WeightEstimate HodgeMinors NormedSpace
open scoped Topology
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {N : Mat r}

theorem grade_zero (D : Chains N) (hn : N = 0) (s : D.Index) : D.grade s = 0 := by
  have he (i : Fin D.k) : D.l i = 0 := by
    by_contra h
    let j : D.Index := ⟨i,⟨1,by omega⟩⟩
    have hh := D.basis_eq j
    change D.B j = (N^1).mulVec (D.v i) at hh
    simp only [hn,pow_one,zero_mulVec] at hh
    exact D.B.ne_zero j hh
  have hh := s.2.isLt
  have ht := he s.1
  unfold Chains.grade
  omega

theorem zero_extension (P : LogPencil w a Q) (hn : P.N = 0) : P.A 0 ∈ polarizedFrames w a Q := by
  have hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N := by simp [hn]
  obtain ⟨D⟩ := exists_chains hr P.nilp
  obtain ⟨H,hH,hf⟩ := pencil_limitFlag P D hr (L:=P.A 0) (fun _ => rfl)
  have he (s : ℂ) : D.dilation s = 1 := by
    apply D.matrix_ext
    intro i
    rw [Chains.dilation,D.graded_basis,grade_zero D hn,zpow_zero,one_smul,one_mulVec]
  have hu : D.project 0 = 1 := by
    apply D.matrix_ext
    intro i
    rw [Chains.project,D.graded_basis,grade_zero D hn,if_pos rfl,one_smul,one_mulVec]
  have hh := pull_limit D hr P.shift P.nilp
  simp only [he,pull,transpose_one,one_mul,mul_one] at hh
  have hq : D.gradedForm hr Q = Q := by
    have hk := tendsto_nhds_unique hh tendsto_const_nhds
    exact Matrix.ext fun i j => (algebraMap ℚ ℂ).injective (congrFun (congrFun hk i) j)
  rw [hq] at hH
  refine ⟨P.det,H,hH,fun p => (same_steps hH.basis P.det ?_ p).symm⟩
  intro i
  have hm : D.Below 0 ((P.A 0).col i) := by
    intro j hj
    rw [grade_zero D hn] at hj
    exact (lt_irrefl _ hj).elim
  have hx := hf.leading 0 (a i) _ (column_mem_step a (P.A 0) i) hm
  simpa only [hu,phase,hn,smul_zero,exp_zero,one_mulVec] using hx

theorem zero_near {X : Type*} [TopologicalSpace X] {x : X} {F : X → Mat r}
    (P : LogPencil w a Q) (hn : P.N = 0) (hc : ContinuousAt F x) (hd : (F x).det ≠ 0)
    (he : ∀ p, step a (F x) p = step a (P.A 0) p) :
    ∀ᶠ y in 𝓝 x, Isotropic w a Q (F y) → F y ∈ polarizedFrames w a Q := by
  obtain ⟨_,H,hH,hh⟩ := zero_extension P hn
  exact hc.tendsto.eventually (eventually_polarized ⟨hd,H,hH,fun p => (he p).trans (hh p)⟩)

end
end ZilberPink.Coordinates.BoundaryPositivity
