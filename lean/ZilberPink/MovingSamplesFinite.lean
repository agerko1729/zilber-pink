import ZilberPink.AAKFinite
import ZilberPink.MovingSamplesBounds

/-!
# Normalized tangent tests on a moving graph

The projection need only agree with the chart on the
sampled member. An ambient holomorphic extension is
used for the maximum argument of AAKMaximum.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Sampling Precision MvPolynomial
open scoped Topology
noncomputable section

section Restricted

variable {X : Type} [TopologicalSpace X] {n m k : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {y : X} (B : M.ImmersedPlot Y y k)
    {j : Fin n} {F : X → Vec m} {P : Matrix (Fin n) (Fin m) ℂ}

private theorem ImmersedPlot.exists_basis_on (hj : M.rep y j ≠ 0) (hF : M.GermAnalytic F y)
    (hp : M.Near y (fun x => x ∈ (Y : Set X) → P.mulVec (F x) = M.chart j x)) :
    ∃ s W, B.GraphBasis j F P s W := by
  let G := fderiv ℂ (F ∘ B.g) 0
  let H := fderiv ℂ (M.chart j ∘ B.g) 0
  let π := P.mulVecLin.toContinuousLinearMap
  have hh : M.Near (B.g 0) (fun t => t ∈ (Y : Set X) → π (F t) = M.chart j t) := by rw [B.center]; exact hp
  have he : π ∘ (F ∘ B.g) =ᶠ[𝓝 0] M.chart j ∘ B.g := ((B.plot.eventually_of_near hh).and B.lands).mono fun _ h => h.1 h.2
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ π.differentiableAt ((B.center.symm ▸ hF).plot B.plot).differentiableAt,π.fderiv] at hd
  let A := LinearMap.toMatrix' H.toLinearMap
  have hi : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v he
    apply B.injective_chart hj
    simpa only [A,LinearMap.toMatrix'_mulVec] using he
  obtain ⟨s,hs,hb⟩ := Precision.exists_bounded_columns A hi
  let R := (A.submatrix s id)⁻¹
  let W : Matrix (Fin m) (Fin k) ℂ := fun i l => G (R.col l) i
  have hh (l) : (P * W).col l = H (R.col l) := DFunLike.congr_fun hd (R.col l)
  have h : P * W = A * R := by
    ext i l
    change (P * W).col l i = A.mulVec (R.col l) i
    rw [hh,show A = LinearMap.toMatrix' H.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨s,W,?_,?_,fun l => ⟨R.col l,rfl,hh l⟩⟩
  · rw [h]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
  rwa [h]

end Restricted

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n m k : ℕ} (M : ProjectiveModel X n)
    {Z : Subvariety X} {K : Set M.Points} {x : X} {j : Fin n} {F : X → Vec m} {s : ℝ}

variable {e : ℕ}

private theorem exists_exp_sample (hK : IsCompact K) (hx : M.point x ∈ K) (hz : x ∈ (Z : Set X))
    (hj : ∀ u ∈ K, M.rep (M.value u) j ≠ 0) (hF : ∀ u ∈ K, M.GermAnalytic F (M.value u))
    (hs : 0 < s) (hk : 3 ≤ k) (hm : m ≤ k) (hR : ∀ u ∈ K, ‖F (M.value u)‖ ≤ graphBound k e)
    (hgap : ∀ u ∈ K, sqLength (M.chart j (M.value u) - M.chart j x) < s^2 → u ∈ interior K) :
    ∃ y ∈ (Z : Set X), M.point y ∈ interior K ∧ sqLength (M.chart j y - M.chart j x) < s^2 ∧
      ∃ B : M.ImmersedPlot Z y (Order.height Z).toNat, ∀ p ∈ tests (Fin m) k, ∀ v,
        ‖polyDiff p (F y) (fderiv ℂ (F ∘ B.g) 0 v)‖^2 ≤
          4 * ‖eval (F y) p‖ * (sqLength (fderiv ℂ (M.chart j ∘ B.g) 0 v) / graphPenalty m k e s) := by
  classical
  let A := tests (Fin m) k
  letI : Fintype A := (tests_finite _ _).fintype
  let q := (Fintype.equivFin A).symm
  let g := fun i (v : Vec m) => eval v (q i).val
  have ha (i v) : AnalyticAt ℂ (g i) v := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hb (u) (hu : u ∈ K) : (∑ i, ‖(g i ∘ F) (M.value u)‖) ≤ totalBound m k * graphBound k (e+1) := by
    calc
      _ ≤ ∑ _ : Fin (Fintype.card A), (2 : ℝ)^(k^3) * graphBound k (e+1) :=
        Finset.sum_le_sum fun i _ => test_abs_le_exp hk hm (q i).property (hR u hu)
      _ ≤ totalBound m k * graphBound k (e+1) := by
        simp only [Finset.sum_const,Finset.card_univ,Nat.card_fin,nsmul_eq_mul,
          ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,totalBound,A]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
  have he := graphPenalty_pos m k e hs
  have hb' (u) (hu : u ∈ K) : graphPenalty m k e s * (∑ i, ‖(g i ∘ F) (M.value u)‖) ≤ s^2 / 2 := by
    refine (mul_le_mul_of_nonneg_left (hb u hu) he.le).trans_eq ?_
    unfold graphPenalty penalty
    have := totalBound_pos m k
    have hd : 0 < graphBound k (e+1) := Real.exp_pos _
    field_simp
  obtain ⟨y,hy,hyK,hclose,B,hv⟩ := M.exists_differential_sample (q := fun i => g i ∘ F) hK hx hz hj
    (fun u hu i => (hF u hu).comp (ha i _)) (sq_pos_of_pos hs) he hgap hb'
  refine ⟨y,hy,hyK,hclose,B,fun p hp v => ?_⟩
  obtain ⟨i,hi⟩ := q.surjective ⟨p,hp⟩
  have hF' : M.GermAnalytic F (B.g 0) := by rw [B.center]; exact hF _ (interior_subset hyK)
  have hd := hv i v
  change ‖fderiv ℂ (g i ∘ (F ∘ B.g)) 0 v‖^2 ≤ _ at hd
  rw [fderiv_comp _ (ha i _).differentiableAt (hF'.plot B.plot).differentiableAt,
    ContinuousLinearMap.comp_apply,Function.comp_apply,B.center] at hd
  simp only [g,hi,Function.comp_apply,Locus.differential] at hd
  exact hd

/-- The derivative bound is independent of the parametrization of the subvariety. -/
theorem exists_exp_basis {d : ℕ} {P : Matrix (Fin n) (Fin m) ℂ} (hK : IsCompact K) (hx : M.point x ∈ K) (hz : x ∈ (Z : Set X))
    (hj : ∀ u ∈ K, M.rep (M.value u) j ≠ 0) (hF : ∀ u ∈ K, M.GermAnalytic F (M.value u))
    (hp : ∀ u ∈ K, M.value u ∈ (Z : Set X) → P.mulVec (F (M.value u)) = M.chart j (M.value u))
    (hs : 0 < s) (hk : 3 ≤ k) (hm : m ≤ k) (hR : ∀ u ∈ K, ‖F (M.value u)‖ ≤ graphBound k e)
    (hgap : ∀ u ∈ K, sqLength (M.chart j (M.value u) - M.chart j x) < s^2 → u ∈ interior K)
    (hd : (Order.height Z).toNat = d) :
    ∃ (a : Fin d → Fin n) (y : X) (W : Matrix (Fin m) (Fin d) ℂ),
      y ∈ (Z : Set X) ∧ M.point y ∈ K ∧ ‖M.chart j y - M.chart j x‖ ≤ s ∧
      (∃ B : M.ImmersedPlot Z y d, B.GraphBasis j F P a W) ∧
      ∀ p ∈ tests (Fin m) k, ∀ i,
        ‖polyDiff p (F y) (W.col i)‖^2 ≤ 4 * ‖eval (F y) p‖ * (n / graphPenalty m k e s) := by
  subst d
  obtain ⟨y,hy,hyK,hclose,B,hv⟩ := M.exists_exp_sample hK hx hz hj hF hs hk hm hR hgap
  have ht : M.Near y (fun x => x ∈ (Z : Set X) → P.mulVec (F x) = M.chart j x) := by
    apply (M.eventually_point_iff y (fun u => M.value u ∈ (Z : Set X) → P.mulVec (F (M.value u)) = M.chart j (M.value u))).mp
    filter_upwards [mem_interior_iff_mem_nhds.mp hyK] with u hu
    exact hp u hu
  obtain ⟨a,W,hB⟩ := B.exists_basis_on (hj _ (interior_subset hyK)) (hF _ (interior_subset hyK)) ht
  refine ⟨a,y,W,hy,interior_subset hyK,norm_le_of_sqLength_le hs.le hclose.le,⟨B,hB⟩,fun p h i => ?_⟩
  obtain ⟨v,he,he'⟩ := hB.lifts i
  have hb : sqLength ((P*W).col i) ≤ n := sqLength_le_of_bounded (fun k => hB.bound k i)
  have hh := hv p h v
  rw [← he,← he'] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (graphPenalty_pos m k e hs).le) (by positivity))

end
end ZilberPink.Coordinates.ProjectiveModel
