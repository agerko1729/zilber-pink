import ZilberPink.ZLClear

/-!
# Affine height of polynomial evaluation
-/

namespace ZilberPink.Precision.HeightLE

open MvPolynomial Separation

variable {K : Type} [Field K] [NumberField K] {ι : Type*} {f : ι → K} {H : ℕ}

theorem pow {x : K} (h : HeightLE x H) (k : ℕ) : HeightLE (x^k) (k*H) := by
  unfold HeightLE at *
  rw [Height.logHeight₁_pow,Nat.cast_mul,mul_assoc,mul_assoc]
  rw [mul_assoc] at h
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem sum (s : Finset ι) (h : ∀ i ∈ s, HeightLE (f i) H) :
    HeightLE (∑ i ∈ s, f i) (s.card*(H+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (K := K) 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact ((h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).mono (by omega)

theorem prod (s : Finset ι) (d : ι → ℕ) (h : ∀ i ∈ s, HeightLE (f i) (d i)) :
    HeightLE (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  unfold HeightLE at *
  rw [Nat.cast_sum,Finset.sum_mul,Finset.sum_mul]
  exact (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_sum h)

theorem value {L : CoeffField} [NumberField L] {n b c : ℕ} {p : MvPolynomial (Fin n) L}
    {x : Fin n → L} (hp : CoeffHeight p c) (hd : p.totalDegree ≤ b) (hx : ∀ i, HeightLE (x i) H) :
    HeightLE (eval x p) ((b+1)^n * (c + b*H + 1)) := by
  have he := support_card_bound (p.map (algebraMap L ℂ))
  simp only [totalDegree,support_map_of_injective _ (algebraMap L ℂ).injective,Fintype.card_fin] at he
  have hc : p.support.card ≤ (b+1)^n := he.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) _)
  rw [eval_eq]
  refine (sum _ (H := c + b*H) ?_).mono (Nat.mul_le_mul_right _ hc)
  intro a ha
  apply (hp a).mul
  have hd' := (le_totalDegree ha).trans hd
  have hh := prod a.support (fun i => a i*H) (fun i _ => (hx i).pow (a i))
  rw [← Finset.sum_mul] at hh
  exact hh.mono (Nat.mul_le_mul_right H hd')

end ZilberPink.Precision.HeightLE
