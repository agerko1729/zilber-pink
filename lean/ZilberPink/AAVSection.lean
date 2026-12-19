import ZilberPink.AAVNorm
import ZilberPink.AAEJacobian

/-!
# A moderate section on the image of a low matrix

Use a full-rank minor fixed along the ultrafilter.
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {E F H : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
  {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u l atTop)

section Bounds

include hu

theorem moderateNorm_pi {I : Type} [Fintype I] {x : ℕ → I → E}
    (h : ∀ i, ModerateNorm l u g (fun a => x a i)) : ModerateNorm l u g x := by
  apply (Moderate.sum hu Finset.univ (fun i _ => h i)).of_norm_le
  refine .of_forall fun a => ?_
  have hd : ‖x a‖ ≤ ∑ i, ‖x a i‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ∑ i, ‖x a i‖ by positivity),abs_norm] using hd

theorem ModerateNorm.of_mul {x : ℕ → E} {y : ℕ → F} {z : ℕ → H}
    (hy : ModerateNorm l u g y) (hz : ModerateNorm l u g z) (h : ∀ᶠ a in l, ‖x a‖ ≤ ‖y a‖ * ‖z a‖) :
    ModerateNorm l u g x :=
  (Moderate.mul hu hy hz).of_norm_le (h.mono fun _ h => by simpa using h)

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ H]

theorem ModerateNorm.comp {B : ℕ → F →L[ℂ] H} {D : ℕ → E →L[ℂ] F}
    (hb : ModerateNorm l u g B) (hd : ModerateNorm l u g D) :
    ModerateNorm l u g (fun a => (B a).comp (D a)) :=
  ModerateNorm.of_mul hu hb hd (.of_forall fun a => (B a).opNorm_comp_le _)

theorem moderateNorm_asOperator {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, Moderate l u g (fun a => A a i j)) :
    ModerateNorm l u g (fun a => Locus.asOperator (A a)) := by
  let T := LinearMap.toContinuousLinearMap (Locus.asOperator (n := n))
  have h : ModerateNorm l u g A := moderateNorm_pi hu fun i => moderateNorm_pi hu fun j => (hA i j).norm
  obtain ⟨C,hC,hb⟩ := T.bound
  have hT : ModerateNorm l u g (fun _ => C) := moderate_const hu (‖C‖ : ℂ)
  apply ModerateNorm.of_mul hu hT h
  refine .of_forall fun a => ?_
  rw [Real.norm_eq_abs,abs_of_pos hC]
  exact hb (A a)

end Bounds

private def embedMap {b n : ℕ} (j : Fin b → Fin n) : Vec b →ₗ[ℂ] Vec n where
  toFun := MinorCorrection.embed j
  map_add' x y := by simp only [MinorCorrection.embed,Pi.add_apply,Pi.single_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [MinorCorrection.embed,Pi.smul_apply,Pi.single_smul,Finset.smul_sum,RingHom.id_apply]

theorem LowMatrix.exists_section {L : Ultrafilter ℕ} {n m : ℕ} {x : ℕ → Vec n}
    {A : ℕ → Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) ℂ)} (hA : LowMatrix L u A)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) :
    ∃ B : ℕ → Vec m →L[ℂ] Vec n, ModerateNorm L u g B ∧
      ∀ᶠ a in (L : Filter ℕ), ∀ v, (systemAt A x a).mulVec (B a ((systemAt A x a).mulVec v)) =
        (systemAt A x a).mulVec v := by
  let C := systemAt A x
  obtain ⟨b,row,col,hc,hi⟩ := (hg.minors hu.2 hA).exists_minor
  have ht := moderate_inv hu (A := fun a => (C a).submatrix row col)
    (fun i j => (hA.entry (row i) (col j)).moderate_eval hu hm) hi
  let P := Locus.selectMap row
  let Q := LinearMap.toContinuousLinearMap (embedMap col)
  let B := fun a => Q.comp ((Locus.asOperator ((C a).submatrix row col)⁻¹).comp P)
  have hp := ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := P))
  have hq := ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := Q))
  refine ⟨B,hq.comp hu ((moderateNorm_asOperator hu ht).comp hu hp),?_⟩
  filter_upwards [hc] with a ha v
  have h := MinorCorrection.mulVec_corrected (C a) row col ha.1 ha.2 v
  rw [MinorCorrection.corrected,Matrix.mulVec_sub,sub_eq_zero] at h
  exact h.symm

end
end ZilberPink.Precision
