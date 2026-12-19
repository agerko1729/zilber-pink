import ZilberPink.DirichletWeightedAccretive

/-!
# Compactness of a common matrix sector
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Metric
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compact_sector {b : ℝ} (hb : 0 < b) : IsCompact {A : Matrix ι ι ℂ | Sector b A} := by
  let K : Set (Matrix ι ι ℂ) := {A | ∀ i j, A i j ∈ closedBall 0 (1/b)}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine hk.of_isClosed_subset ?_ (fun _ h i j => mem_closedBall_zero_iff.mpr (Sector.entry h hb i j))
  simp only [Sector,setOf_forall]
  apply isClosed_iInter
  intro x
  have hc : Continuous (fun A : Matrix ι ι ℂ => A.mulVec x) := continuous_id.matrix_mulVec continuous_const
  exact isClosed_le (continuous_const.mul (continuous_const.add (hc.norm.pow 2)))
    (Complex.continuous_re.comp (continuous_const.dotProduct hc))

omit [DecidableEq ι] in
private theorem sector_of_unit {A : Matrix ι ι ℂ} {b : ℝ}
    (h : ∀ x : ι → ℂ, ‖x‖ = 1 → b*(‖x‖^2+‖A.mulVec x‖^2) ≤ (star x ⬝ᵥ A.mulVec x).re) : Sector b A := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y,norm_smul,hn.ne']
  have he : ‖x‖ • y = x := by simp [y,smul_smul,hn.ne']
  have hscaled (t : ℝ) (ht : 0 ≤ t) : b*(‖t • y‖^2+‖A.mulVec (t • y)‖^2) ≤
      (star (t • y) ⬝ᵥ A.mulVec (t • y)).re := by
    rw [mulVec_smul,norm_smul t y,norm_smul t (A.mulVec y),Real.norm_of_nonneg ht,star_smul,star_trivial t,
      smul_dotProduct,dotProduct_smul,Complex.smul_re,Complex.smul_re]
    simp only [smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg t)]
  simpa only [he] using hscaled ‖x‖ hn.le

omit [DecidableEq ι] in
theorem exists_uniform_sector {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {F : ℝ × X → Matrix ι ι ℂ} (hf : Continuous F) (hpos : ∀ y ∈ K, Accretive (F (0,y))) :
    ∃ b : ℝ, 0 < b ∧ ∀ y ∈ K, Sector b (F (b,y)) := by
  let S := sphere (0 : ι → ℂ) 1
  let H := fun p : ℝ × X × (ι → ℂ) => (F (p.1,p.2.1)).mulVec p.2.2
  let W := fun p : ℝ × X × (ι → ℂ) => p.1*(‖p.2.2‖^2+‖H p‖^2)
  let Q := fun p : ℝ × X × (ι → ℂ) => (star p.2.2 ⬝ᵥ H p).re
  have hH : Continuous H := (hf.comp (continuous_fst.prodMk continuous_snd.fst)).matrix_mulVec continuous_snd.snd
  have hW : Continuous W := continuous_fst.mul ((continuous_snd.snd.norm.pow 2).add (hH.norm.pow 2))
  have hQ : Continuous Q := Complex.continuous_re.comp (continuous_snd.snd.star.dotProduct hH)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v ∈ K ×ˢ S, W (t,v) < Q (t,v) := by
    apply (hk.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
    rintro ⟨y,x⟩ ⟨hy,hx⟩
    have hn : x ≠ 0 := by intro hz; simp [hz] at hx
    apply hW.continuousAt.eventually_lt hQ.continuousAt
    simpa only [W,Q,H,zero_mul] using hpos y hy x hn
  obtain ⟨b,hb,h⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨b,hb,fun y hy => sector_of_unit fun x hx => (h (y,x) ⟨hy,?_⟩).le⟩
  simpa only [S,mem_sphere,dist_zero_right] using hx

end
end ZilberPink.Energy.Dirichlet.Weighted
