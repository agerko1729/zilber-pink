import ZilberPink.AdjointMotionRatios
import ZilberPink.AdjointMotionMoments
import ZilberPink.ScottLogTrace

/-! Either ordinary trace is infinitesimally determined by finite power traces in the other representation. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open GroupRigidity

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {A : Mat r} {B : Mat D.s} (δ : ArithmeticDerivation)

theorem original_killed (hA : A ∈ V.algebraicMonodromy z) (hB : B ∈ D.E.bracketGroup)
    (h : D.E.Acts A B) (hv : ∀ i, δ (moments B i) = 0) : δ A.trace = 0 := by
  obtain ⟨u,hu⟩ := (D.existsUnique_inner _ (logMatrix_derives D.E δ hB)).exists
  obtain ⟨L,hL⟩ := inner_of_moments δ hB.1 hv
  obtain ⟨x,hx⟩ := project_coboundary D hB (hu.trans hL)
  have hd := (V.rational_algebraicMonodromy z).det_ne hA
  refine trace_killed δ (B:=D.E.asMatrix ℂ x) hd ?_
  rw [ScottLog.log_acts_value δ D h hA hB.1 hu,hx,map_sub,
    h x,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]

private theorem kills_sum (s : Multiset ℂ) (h : ∀ x ∈ s, δ x = 0) : δ s.sum = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons,map_add,h a (Multiset.mem_cons_self _ _),
      ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)),add_zero]

theorem moving_killed {s : ℕ} (E : IntegralEmbedding (r*r) s) {U : Mat s}
    (hd : A.det ≠ 0) (h : E.Acts A U) (hv : ∀ i, δ (moments A i) = 0) : δ U.trace = 0 := by
  obtain ⟨F⟩ := exists_frame A
  rw [trace_eq_sum_roots_charpoly]
  apply kills_sum
  intro t ht
  have he : Module.End.HasEigenvalue U.mulVecLin t := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,charpoly_mulVecLin]
    exact Polynomial.isRoot_of_mem_roots ht
  obtain ⟨v,hv'⟩ := he.exists_hasEigenvector
  have hn : E.asMatrix ℂ v ≠ 0 := fun h => hv'.2 ((E.left_asMatrix ℂ).injective (h.trans (map_zero _).symm))
  have ht' : A * E.asMatrix ℂ v = t • (E.asMatrix ℂ v * A) := by
    rw [h v,show U.mulVec v = t • v from hv'.apply_eq_smul,map_smul,smul_mul_assoc]
  obtain ⟨i,j,hj,he⟩ := F.ratio hd hn ht'
  have hh := congrArg δ he
  rw [F.diag_killed δ hv i,δ.leibniz,F.diag_killed δ hv j,smul_zero,zero_add,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hj

theorem original_algebraic (hA : A ∈ V.algebraicMonodromy z) (hB : B ∈ D.E.bracketGroup)
    (h : D.E.Acts A B) (hv : ∀ i, IsAlgebraic ℚ (moments B i)) : IsAlgebraic ℚ A.trace :=
  ArithmeticDerivation.detects fun δ => original_killed D δ hA hB h (fun i => δ.kills (hv i))

theorem moving_algebraic {s : ℕ} (E : IntegralEmbedding (r*r) s) {U : Mat s}
    (hd : A.det ≠ 0) (h : E.Acts A U) (hv : ∀ i, IsAlgebraic ℚ (moments A i)) : IsAlgebraic ℚ U.trace :=
  ArithmeticDerivation.detects fun δ => moving_killed δ E hd h (fun i => δ.kills (hv i))

end
end ZilberPink.AdjointMotion
