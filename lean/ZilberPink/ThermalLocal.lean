import ZilberPink.ThermalColumns

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

namespace Matrices
variable {q d l p : ℕ} {T : Mat q d l} {τ : ℝ}

/-- Local rules for one placement and one archimedean sample. Scores
may be real even if the unscored matrix has algebraic entries. -/
structure LocalPrice (q d l : ℕ) (τ : ℝ) where
  value : ∀ p, MatPower q d l p → ℝ
  width : ℝ
  pos : 0 < width
  scalar : ∀ p A, A ≠ 0 → ∀ b : ℝ, value p ((Real.exp (b/τ):ℂ) • A) = value p A + b
  tensor : ∀ p (A : Mat q d l), 0 < p → power A p ≠ 0 →
    value p (power A p) = p * value 1 (power A 1)
  project : ∀ p A (x : Counts p l), projection x A ≠ 0 → value p (projection x A) ≤ value p A
  addition : ∀ p (A : Counts p l → MatPower q d l p), (∑ x, A x) ≠ 0 →
    Real.exp (value p (∑ x, A x)/width) ≤
      ∑ x, if A x = 0 then 0 else Real.exp (value p (A x)/width)

namespace LocalPrice
variable (P : LocalPrice q d l τ)

theorem sum_bound (A : Counts p l → MatPower q d l p) (hn : (∑ x, A x) ≠ 0) :
    ∃ x, A x ≠ 0 ∧ P.value p (∑ i, A i) ≤ P.value p (A x) + P.width*l*Real.log (p+1) := by
  let u := P.value p (∑ i, A i)
  let v := Real.exp (u/P.width) / ((p:ℝ)+1)^l
  have hv : 0 < v := by unfold v;positivity
  have he : ∑ _ : Counts p l, v = Real.exp (u/P.width) := by
    simp only [Finset.sum_const,Finset.card_univ,Counts,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨x,_,hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (he.le.trans (P.addition p A hn))
  have hm : A x ≠ 0 := fun h => by rw [if_pos h] at hx; exact hv.not_ge hx
  rw [if_neg hm] at hx
  have hl := Real.log_le_log hv hx
  unfold v at hl
  rw [Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_exp,Real.log_pow] at hl
  refine ⟨x,hm,?_⟩
  have hw := P.pos
  field_simp at hl
  change u ≤ _
  linarith only [hl]

def scoredValue (T : Mat q d l) (s : Fin l → ℝ) := P.value 1 (power (scored T s τ) 1)

theorem price_scored (s : Fin l → ℝ) (x : Counts p l) (hn : sector T x ≠ 0) :
    P.value p (sector (scored T s τ) x) = P.value p (sector T x) + score s x := by
  rw [sector_scored,P.scalar p _ hn]

private theorem power_ne (x : Counts p l) (h : sector T x ≠ 0) : power T p ≠ 0 := by
  intro hn
  apply h
  ext i j
  simp [sector,projection,hn]

theorem projected (s : Fin l → ℝ) (x : Counts p l) (hp : 0 < p) (hn : sector T x ≠ 0) :
    P.value p (sector T x)/p + score s x/p ≤ P.scoredValue T s := by
  have hm := (sector_scored_ne T s τ x).mpr hn
  have he := P.project p (power (scored T s τ) p) x hm
  change P.value p (sector (scored T s τ) x) ≤ _ at he
  rw [P.price_scored s x hn,P.tensor p _ hp (power_ne x hm)] at he
  rw [← add_div,div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
  exact he

theorem soft_bound (s : Fin l → ℝ) (hp : 0 < p) (hx : ∃ x : Counts p l, sector T x ≠ 0) :
    ∃ x : Counts p l, sector T x ≠ 0 ∧ P.scoredValue T s ≤
      P.value p (sector T x)/p + score s x/p + (P.width*l)*Real.log (p+1)/p := by
  obtain ⟨x,hx⟩ := hx
  have hn := power_ne x ((sector_scored_ne T s τ x).mpr hx)
  obtain ⟨y,hy,hu⟩ := P.sum_bound (sector (scored T s τ) (p := p)) (by rwa [power_decomposition])
  have hm := (sector_scored_ne T s τ y).mp hy
  refine ⟨y,hm,?_⟩
  rw [power_decomposition,P.tensor p _ hp hn,P.price_scored s y hm] at hu
  rw [← add_div,← add_div,le_div_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
  exact hu

end LocalPrice
end Matrices
end
end ZilberPink.Thermal
