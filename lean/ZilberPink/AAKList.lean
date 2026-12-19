import ZilberPink.AAKMaximum
import ZilberPink.AAKBound
import ZilberPink.ZLJacobian
import ZilberPink.PolynomialDifferential

/-!
# One regular point for the entire finite list of affine tests
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Sampling Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n m k : ℕ} (M : ProjectiveModel X n)
    {Z : Subvariety X} {K : Set M.Points} {x : X} {j : Fin n} {F : X → Vec m} {s : ℝ}

theorem exists_test_sample (hK : IsCompact K) (hx : M.point x ∈ K) (hz : x ∈ (Z : Set X))
    (hj : ∀ u ∈ K, M.rep (M.value u) j ≠ 0) (hF : ∀ u ∈ K, M.GermAnalytic F (M.value u))
    (hs : 0 < s) (hk : 3 ≤ k) (hm : m ≤ k) (hR : ∀ u ∈ K, ‖F (M.value u)‖ ≤ k)
    (hgap : ∀ u ∈ K, sqLength (M.chart j (M.value u) - M.chart j x) < s^2 → u ∈ interior K) :
    ∃ y ∈ (Z : Set X), M.point y ∈ interior K ∧ sqLength (M.chart j y - M.chart j x) < s^2 ∧
      ∃ B : M.ImmersedPlot Z y (Order.height Z).toNat, ∀ p ∈ tests (Fin m) k, ∀ v,
        ‖polyDiff p (F y) (fderiv ℂ (F ∘ B.g) 0 v)‖^2 ≤
          4 * ‖eval (F y) p‖ * (sqLength (fderiv ℂ (M.chart j ∘ B.g) 0 v) / penalty m k s) := by
  classical
  let A := tests (Fin m) k
  letI : Fintype A := (tests_finite _ _).fintype
  let q := (Fintype.equivFin A).symm
  let g := fun i (v : Vec m) => eval v (q i).val
  have ha (i v) : AnalyticAt ℂ (g i) v := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hb (u) (hu : u ∈ K) : (∑ i, ‖(g i ∘ F) (M.value u)‖) ≤ totalBound m k := by
    calc
      _ ≤ ∑ _ : Fin (Fintype.card A), (2 : ℝ)^(k^3) :=
        Finset.sum_le_sum fun i _ => test_abs_le hk hm (q i).property (hR u hu)
      _ ≤ totalBound m k := by
        simp only [Finset.sum_const,Finset.card_univ,Nat.card_fin,nsmul_eq_mul,
          ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,totalBound,A]
        exact le_add_of_nonneg_left zero_le_one
  have he := penalty_pos m k hs
  have hb' (u) (hu : u ∈ K) : penalty m k s * (∑ i, ‖(g i ∘ F) (M.value u)‖) ≤ s^2 / 2 := by
    refine (mul_le_mul_of_nonneg_left (hb u hu) he.le).trans_eq ?_
    unfold penalty
    have := totalBound_pos m k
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

end
end ZilberPink.Coordinates.ProjectiveModel
