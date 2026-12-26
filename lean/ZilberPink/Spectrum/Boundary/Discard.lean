import ZilberPink.Spectrum.Boundary.Grid
import ZilberPink.Spectrum.Local.Minor
import Mathlib.Data.Nat.Choose.Sum

/-!
# Local norms of placed arrays and type sums

Grouping legs permutes the scalar entries. On a grid the local norm
therefore factors over all tiles. Within one tile the triangle
inequality gives a binomial bound for each type.
-/

namespace ZilberPink.Spectrum.LocalNorm
open Raw
open private Raw.packed from ZilberPink.Spectrum.Boundary.Types
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]

theorem frobenius_merge (a : AbsoluteValue K ℝ) (φ : ι → τ) (A : Raw ι K) :
    (frobenius a).norm (merge φ A) = (frobenius a).norm A :=
  congrArg Real.sqrt ((mergeIndex φ A).sum_comp (fun x => a (A.val x)^2))

theorem archimedean_merge (σ : K →+* ℂ) (φ : ι → τ) (A : Raw ι K) :
    (archimedean σ).norm (merge φ A) = (archimedean σ).norm A :=
  frobenius_merge (NumberField.place σ) φ A

theorem maximum_merge (a : AbsoluteValue K ℝ) (φ : ι → τ) (A : Raw ι K) :
    (maximum a).norm (merge φ A) = (maximum a).norm A := by
  apply le_antisymm
  · exact maximum_le a _ ((maximum a).nonneg A) fun x => (maximum a).entry_le A (mergeIndex φ A x)
  exact maximum_le a _ ((maximum a).nonneg _) fun x =>
    (maximum a).entry_le (merge φ A) ((mergeIndex φ A).symm x)

variable (F : LocalNorm ι K)

theorem zero {A : Raw ι K} (h : A.val = 0) : F.norm A = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (F.nonneg A)
  rw [F.pos,h]
  simp

theorem sum {α : Type*} (A : Raw ι K) (s : Finset α) (u : α → A.Index → K) :
    F.norm {A with val := ∑ i ∈ s, u i} ≤ ∑ i ∈ s, F.norm {A with val := u i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (F.zero rfl).le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (F.add A _ _).trans (add_le_add_right ih _)

private theorem norm_packed {q : ℕ} (A : Fin q → Raw ι K) :
    F.norm (Raw.packed A) = ∏ j, F.norm (A j) := by
  induction q with
  | zero =>
    have he : (Raw.packed A).Relabel .one :=
      ⟨fun i => Equiv.ofUnique (∀ j, (A j).site i) Unit,fun _ => by simp [Raw.packed,Raw.one]⟩
    rw [he.elim (F.reindex _ _),F.one,Fin.prod_univ_zero]
  | succ q ih =>
    have he : (Raw.packed A).Relabel ((A 0).times (Raw.packed fun j : Fin q => A j.succ)) :=
      ⟨fun i => (Fin.consEquiv (fun j => (A j).site i)).symm,fun _ => Fin.prod_univ_succ _⟩
    rw [he.elim (F.reindex _ _),F.times,ih,Fin.prod_univ_succ]

open private Raw.typeWord Raw.split_prod from ZilberPink.Spectrum.Boundary.Types in
theorem typeSum (A : Raw ι K) (e z : A.Index → K) (l i : ℕ) :
    F.norm {A.power l with val := Raw.typeSum A e z l i} ≤
      (l.choose i:ℝ) * F.norm {A with val := e}^(l-i) * F.norm {A with val := z}^i := by
  refine (F.sum (A.power l) _ (Raw.typeWord A e z l)).trans_eq ?_
  have he (s : Finset (Fin l)) (hs : s ∈ Finset.univ.powersetCard i) :
      F.norm {A.power l with val := Raw.typeWord A e z l s} =
        F.norm {A with val := e}^(l-i) * F.norm {A with val := z}^i := by
    let T (j) := {A with val := if j ∈ s then z else e}
    change F.norm (Raw.packed T) = _
    rw [norm_packed]
    have ht (j) : F.norm (T j) = if j ∈ s then F.norm {A with val := z} else F.norm {A with val := e} := by
      unfold T
      split <;> rfl
    simp_rw [ht]
    rw [Raw.split_prod,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_fin,(Finset.mem_powersetCard.mp hs).2,mul_comm]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,Finset.card_fin,nsmul_eq_mul,mul_assoc]

theorem grid (F' : LocalNorm τ K) {t : ℕ}
    (B : Raw ι K) (ψ : Fin t → τ → ι) (A : Raw τ K) (n : ℕ) (u : Fin t → (A.power n).Index → K)
    (h : ∀ b T, F.norm (merge (ψ b) T) = F'.norm T) :
    F.norm {(Raw.grid B ψ A).power n with val := gridVal B ψ A n u} =
      (F.norm B)^n * ∏ b, F'.norm {A.power n with val := u b} := by
  obtain ⟨e,he⟩ := Raw.grid_relabel B ψ A n u
  rw [F.reindex _ _ e he,F.times,F.power,norm_packed]
  simp only [h]

end
end ZilberPink.Spectrum.LocalNorm

/-!
## Norm of the terms with few occurrences of the second array

At the end of §A5 of OpenAI's *Adelic comparison for tensors and
Hodge filtrations*, one keeps the types of nonnegative total weight.
On the remaining types the log norm per tile is at most −100,
before counting words. Their binomial multiplicities sum to at most
two to the power of the total number of tiles. The other factors,
including the scaffold, are collected in a single array.
-/

namespace ZilberPink.Spectrum.LocalNorm
noncomputable section
variable {n t : ℕ} {E Z α : ℝ}

/-- Convert logarithmic bounds on the nonzero branches to finite
exponents. This avoids taking the logarithm of zero in the mixture. -/
theorem discard_exponents {x y : ℝ} (hα : α < 1)
    (he : 0 < x → Real.log x ≤ -100)
    (hm : 0 < x → 0 < y → (1-α)*Real.log x + α*Real.log y ≤ -100) :
    ∃ E Z : ℝ, x ≤ Real.exp E ∧ y ≤ Real.exp Z ∧ E ≤ -100 ∧ (1-α)*E+α*Z ≤ -100 := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · exact ⟨Real.log x, Real.log y, Real.le_exp_log x, Real.le_exp_log y, he hx, hm hx hy⟩
    refine ⟨Real.log x, Real.log x, Real.le_exp_log x,
      (le_of_not_gt hy).trans (Real.exp_nonneg _), he hx, ?_⟩
    linarith only [he hx]
  let E := min (-100) ((-100-α*Real.log y)/(1-α))
  refine ⟨E, Real.log y, (le_of_not_gt hx).trans (Real.exp_nonneg _), Real.le_exp_log y,
    min_le_left _ _, ?_⟩
  have ht := (le_div_iff₀ (sub_pos.mpr hα)).mp (show E ≤ (-100-α*Real.log y)/(1-α) from min_le_right _ _)
  linarith only [ht]

open Filter in
open scoped Topology in
/-- The two numerical hypotheses for the discarded norm hold eventually
if the number of tiles divided by the square of the scale tends to a
number greater than one half, and the other log norm grows subquadratically. -/
theorem eventually_discard_scale {T : ℕ → ℕ} {G : ℕ → ℝ} {m : ℝ} (hm : 1/2 < m)
    (hT : Tendsto (fun J : ℕ => (T J:ℝ)/(J:ℝ)^2) atTop (𝓝 m))
    (hG : Tendsto (fun J : ℕ => G J/(J:ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ J : ℕ in atTop, (J:ℝ)^2/2 ≤ (T J:ℝ) ∧ G J ≤ 39*(J:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop 0, hT.eventually_const_lt hm,
    hG.eventually_lt_const (show (0:ℝ) < 39 by norm_num)] with J hJ ht hg
  have hp : 0 < (J:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hJ) _
  refine ⟨?_, (div_le_iff₀ hp).mp hg.le⟩
  linarith only [(le_div_iff₀ hp).mp ht.le]

private theorem mixture {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (h : k ≤ α*a)
    (he : E ≤ -100) (hm : (1-α)*E+α*Z ≤ -100) :
    a*E+k*(Z-E) ≤ -100*a := by
  rcases le_total Z E with hze | hez
  · linarith only [mul_le_mul_of_nonneg_left he ha, mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hze)]
  linarith only [mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hez)]

private theorem type_estimate (v : Fin t → Fin (n+1))
    (h : (↑(∑ b, (v b).val) : ℝ) ≤ α*n*t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x ≤ Real.exp E) (hz : y ≤ Real.exp Z)
    (hE : E ≤ -100) (hm : (1-α)*E+α*Z ≤ -100) :
    (∏ b, (n.choose (v b).val:ℝ) * x^(n-(v b).val) * y^(v b).val) ≤
      (∏ b, (n.choose (v b).val:ℝ)) * Real.exp (-100*n*t) := by
  have hterm (b : Fin t) :
      x^(n-(v b).val) * y^(v b).val ≤ Real.exp ((n:ℝ)*E + (v b).val*(Z-E)) := by
    refine (mul_le_mul (pow_le_pow_left₀ hx he _) (pow_le_pow_left₀ hy hz _)
      (pow_nonneg hy _) (pow_nonneg (Real.exp_nonneg _) _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      Nat.cast_sub (Nat.le_of_lt_succ (v b).isLt)]
    congr 1
    ring
  have hs : (∑ b, ((n:ℝ)*E + (v b).val*(Z-E))) ≤ -100*n*t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      ← Nat.cast_sum]
    have hh := mixture (show (0:ℝ) ≤ n*t by positivity) (Nat.cast_nonneg (∑ b, (v b).val))
      (by simpa only [mul_assoc] using h) hE hm
    linarith only [hh]
  calc
    _ ≤ ∏ b, (n.choose (v b).val:ℝ) * Real.exp ((n:ℝ)*E + (v b).val*(Z-E)) := by
      apply Finset.prod_le_prod (by intros; positivity)
      intro b _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hterm b) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem type_count (n t : ℕ) :
    (∑ v : Fin t → Fin (n+1), ∏ b, (n.choose (v b).val:ℝ)) = (2:ℝ)^(n*t) := by
  rw [← Fintype.prod_sum (fun (_ : Fin t) (k : Fin (n+1)) => (n.choose k.val:ℝ)),
    Finset.prod_const, Finset.card_fin, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
    Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

private theorem count_estimate (n t : ℕ) :
    (2:ℝ)^(n*t) * Real.exp (-100*n*t) ≤ Real.exp (-99*n*t) := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he _) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_mul]
  congr 1
  ring

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {K : Type*} [Field K] (F : LocalNorm ι K) (F' : LocalNorm τ K)
  (B : Raw ι K) (ψ : Fin t → τ → ι) (A : Raw τ K) (e z : A.Index → K)
  (hmerge : ∀ b T, F.norm (Raw.merge (ψ b) T) = F'.norm T)
  (he : F'.norm {A with val := e} ≤ Real.exp E)
  (hz : F'.norm {A with val := z} ≤ Real.exp Z) (hE : E ≤ -100) (hm : (1-α)*E+α*Z ≤ -100)

include hmerge he hz hE hm

/-- Any collection of types with total count at most the threshold
obeys this estimate. Neither array needs to be nonzero. -/
theorem gridSum_low (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P k → (k:ℝ) ≤ α*n*t) :
    F.norm {(Raw.grid B ψ A).power n with val := Raw.gridSum B ψ A e z n P} ≤
      F.norm B^n * Real.exp (-99*n*t) := by
  let X := (Raw.grid B ψ A).power n
  let T := fun v : Fin t → Fin (n+1) =>
    if P (∑ b, (v b).val) then Raw.gridType B ψ A e z n v else 0
  have hb : 0 ≤ F.norm B^n := pow_nonneg (F.nonneg _) _
  have hv (v : Fin t → Fin (n+1)) :
      F.norm {X with val := T v} ≤ F.norm B^n *
        ((∏ b, (n.choose (v b).val:ℝ)) * Real.exp (-100*n*t)) := by
    by_cases hp : P (∑ b, (v b).val)
    · simp only [T, if_pos hp, X, Raw.gridType]
      rw [F.grid F' _ _ _ _ _ hmerge]
      apply mul_le_mul_of_nonneg_left _ hb
      exact (Finset.prod_le_prod (fun _ _ => F'.nonneg _) (fun b _ => F'.typeSum A e z n (v b).val)).trans
        (type_estimate v (hP _ hp) (F'.nonneg _) (F'.nonneg _) he hz hE hm)
    rw [F.zero (by change T v = 0; exact if_neg hp)]
    exact mul_nonneg hb (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Real.exp_nonneg _))
  refine (F.sum X Finset.univ T).trans ((Finset.sum_le_sum fun v _ => hv v).trans ?_)
  rw [← Finset.mul_sum, ← Finset.sum_mul, type_count]
  exact mul_le_mul_of_nonneg_left (count_estimate n t) hb

/-- Discard precisely the types of strictly negative weight. -/
theorem grid_discard (n : ℕ) :
    F.norm {(Raw.grid B ψ A).power n with
      val := Raw.gridSum B ψ A e z n (fun k => (k:ℝ) < α*n*t)} ≤
      F.norm B^n * Real.exp (-99*n*t) :=
  F.gridSum_low F' B ψ A e z hmerge he hz hE hm n _ (fun _ h => h.le)

/-- Half the reference tile count is enough when all other factors
have combined log norm at most 39 times the square of the scale. -/
theorem grid_discard_scale (n J : ℕ) (ht : (J:ℝ)^2/2 ≤ t) (hb : Real.log (F.norm B) ≤ 39*(J:ℝ)^2) :
    F.norm {(Raw.grid B ψ A).power n with
      val := Raw.gridSum B ψ A e z n (fun k => (k:ℝ) < α*n*t)} ≤ Real.exp (-10*(J:ℝ)^2*n) := by
  refine (F.grid_discard F' B ψ A e z hmerge he hz hE hm n).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (F.nonneg B) (Real.le_exp_of_log_le hb) n)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h : 39*(J:ℝ)^2 - 99*t ≤ -10*(J:ℝ)^2 := by linarith only [ht, sq_nonneg (J:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

end
end ZilberPink.Spectrum.LocalNorm
