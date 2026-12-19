import ZilberPink.WeilBandCoefficients

/-!
# Solving a small linear perturbation of the identity

Cayley-Hamilton expresses its inverse using finitely many powers
with coefficients converging to finite limits.
-/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix Module
open scoped Topology

noncomputable section

variable {r : ℕ} {g : Scale r} {N : Mat r}

def solution (T : Module.End ℂ (Mat r)) : Mat r :=
  -(T.charpoly.coeff 0)⁻¹ • ∑ j ∈ Finset.range (finrank ℂ (Mat r)), T.charpoly.coeff (j+1) • (T^j) 1

theorem solution_eq (T : Module.End ℂ (Mat r)) (hT : T.charpoly.coeff 0 ≠ 0) : T (solution T) = 1 := by
  have h := LinearMap.congr_fun T.aeval_self_charpoly (1 : Mat r)
  rw [Polynomial.aeval_eq_sum_range,LinearMap.charpoly_natDegree,Finset.sum_range_succ'] at h
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,pow_succ',pow_zero,
    Module.End.one_apply,Module.End.mul_apply,LinearMap.zero_apply] at h
  simp only [solution,map_smul,map_sum]
  rw [eq_neg_of_add_eq_zero_left h,neg_smul,smul_neg,neg_neg,smul_smul,inv_mul_cancel₀ hT,one_smul]

theorem solve {T : ℕ → Module.End ℂ (Mat r)}
    (h : ∀ (A : Family r) L, Tendsto A atTop (𝓝 L) → Tendsto (fun n => T n (A n)) atTop (𝓝 L))
    (ht : ∀ A, Band g N A → Band g N (fun n => T n (A n))) :
    ∃ U : Family r, Band g N U ∧ Tendsto U atTop (𝓝 1) ∧ ∀ᶠ n in atTop, T n (U n) = 1 := by
  let U := fun n => solution (T n)
  have hc (k) := tendsto_charpoly_coeff (fun A => h _ A tendsto_const_nhds) k
  have hb := ((hc 0).inv₀ charpoly_zero_ne).neg
  have hp (j : ℕ) : Band g N (fun n => (T n ^ j) 1) ∧ Tendsto (fun n => (T n ^ j) 1) atTop (𝓝 1) := by
    induction j with
    | zero => simp only [pow_zero,Module.End.one_apply];exact ⟨band_one g N,tendsto_const_nhds⟩
    | succ j ih =>
      simp only [pow_succ',Module.End.mul_apply]
      exact ⟨ht _ ih.1,h _ _ ih.2⟩
  let M := Finset.range (finrank ℂ (Mat r))
  let F := fun j n => (T n).charpoly.coeff (j+1) • (T n ^ j) 1
  have hf : Band g N (fun n => ∑ j ∈ M, F j n) := by
    rw [show (fun n => ∑ j ∈ M, F j n) = ∑ j ∈ M, F j by funext n;rw [Finset.sum_apply]]
    exact Band.sum M F fun j _ => (hp j).1.scale ⟨_,hc _⟩
  have he : ∀ᶠ n in atTop, T n (U n) = 1 :=
    ((hc 0).eventually_ne charpoly_zero_ne).mono fun n hn => solution_eq _ hn
  have hl : Limit U := ⟨_,hb.smul (tendsto_finsetSum M fun j _ => (hc (j+1)).smul (hp j).2)⟩
  obtain ⟨L,hL⟩ := hl
  have hh : L = 1 := tendsto_nhds_unique ((h _ _ hL).congr' he) tendsto_const_nhds
  exact ⟨U,hf.scale ⟨_,hb⟩,hh ▸ hL,he⟩

end
end ZilberPink.Coordinates.WeilBand
