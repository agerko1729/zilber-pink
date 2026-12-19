import ZilberPink.ThermalMatrices

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

namespace Matrices
variable {q d l p : ℕ} {T : Mat q d l}

structure Slice (T : Mat q d l) where
  p : ℕ
  pos : 0 < p
  x : Counts p l
  ne : sector T x ≠ 0

theorem Slice.real_pos (i : Slice T) : 0 < (i.p : ℝ) := Nat.cast_pos.mpr i.pos

/-- Each pivot is an identity block with zero entries in all other blocks. -/
structure Pivots (T : Mat q d l) where
  row : 0 < q
  dim : 0 < d
  label : Fin q ↪ Fin l
  entry : ∀ i j, T i (label j.1,j.2) = (1 : Matrix (Index q d) (Index q d) ℂ) i j

variable (P : Pivots T)

theorem count_label (v : Word p q) (j : Fin q) : count (P.label ∘ v) (P.label j) = count v j := by
  ext
  simp only [count,Function.comp_apply,P.label.injective.eq_iff]

theorem count_labels_eq (v w : Word p q) :
    count (P.label ∘ v) = count (P.label ∘ w) ↔ count v = count w := by
  constructor
  · intro h
    funext i
    rw [← count_label P,← count_label P,h]
  · intro h
    funext i
    by_cases hi : i ∈ range P.label
    · obtain ⟨j,rfl⟩ := hi
      rw [count_label P,count_label P,h]
    have hz (j : Fin q) : P.label j ≠ i := fun he => hi ⟨j,he⟩
    ext
    simp [count,hz]

def Pivots.slice (hp : 0 < p) (v : Word p q) : Slice T where
  p := p
  pos := hp
  x := count (P.label ∘ v)
  ne := by
    let w := fun k => (v k,(⟨0,P.dim⟩ : Fin d))
    let u := fun k => (P.label (v k),(⟨0,P.dim⟩ : Fin d))
    have h : sector T (count (P.label ∘ v)) w u = 1 := by
      unfold sector projection
      rw [if_pos (show count (fun k => (u k).1) = count (P.label ∘ v) from rfl)]
      refine Finset.prod_eq_one fun k _ => ?_
      exact (P.entry (w k) (w k)).trans (by simp)
    intro hn
    rw [hn] at h
    exact zero_ne_one h

def Slice.meanScore (i : Slice T) (s : Fin l → ℝ) := score s i.x / i.p

theorem Pivots.floor {s : Fin l → ℝ} {b : ℝ} (hs : ∀ i, b ≤ s (P.label i))
    {H : ℝ → Slice T → ℝ}
    (h : ∀ a, 0 < a → ∀ p (hp : 0 < p) (v : Word p q),
      a * (Real.log d + Real.log (multiplicity (count v))/p) ≤ H a (P.slice hp v)) :
    ∀ a, 0 < a → ∀ ε > 0, ∃ i, b-ε < H a i + i.meanScore s - a*(Real.log d+Real.log q) := by
  apply floor_of_pivots P.row
  intro a ha p hp x hx
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hx
  have he : count v = x := (Finset.mem_filter.mp hv).2
  refine ⟨P.slice hp v,?_⟩
  have ht := h a ha p hp v
  rw [he] at ht
  have hu : b ≤ (P.slice hp v).meanScore s := by
    change b ≤ score s (count (P.label ∘ v)) / p
    rw [score_count,le_div_iff₀ (Nat.cast_pos.mpr hp)]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs (v i))
  linarith only [ht,hu]

end Matrices
end
end ZilberPink.Thermal
