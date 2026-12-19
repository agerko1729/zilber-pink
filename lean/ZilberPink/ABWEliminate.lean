import ZilberPink.ABWTurn

/-!
# Isolating a vector in the remaining coordinates

At most q two-coordinate Bézout operations are needed.
The bound records each operation as a polynomial in the
current maximum of the input and frame sizes.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

namespace Frame

def turnBound (q h : ℕ) : ℕ := h + q * (2+3*(h*h)+(h*h)*(h*h)) * h

def pivotBound (q h : ℕ) : ℕ → ℕ
  | 0 => h
  | t+1 => turnBound q (pivotBound q h t)

theorem le_pivotBound (q h t : ℕ) : h ≤ pivotBound q h t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (Nat.le_add_right _ _)

variable (F : Frame q) (v : ZVec q) {h : ℕ} (hF : F.weight ≤ h) (hv : height v ≤ h)
    (p : Fin q) (hp : dotProduct (F.cov p) v ≠ 0)

include hF hv hp in
private theorem bounded_turn (j : Fin q) (hj : p ≠ j) :
    ∃ T : Turn, (F.turn T hj).weight ≤ turnBound q h ∧
      dotProduct ((F.turn T hj).cov p) v ≠ 0 ∧ dotProduct ((F.turn T hj).cov j) v = 0 := by
  obtain ⟨T,ha,hb,ht⟩ := exists_turn _ (dotProduct (F.cov j) v) hp
  refine ⟨T,?_,by rwa [dot_turn_left],by rwa [dot_turn_right]⟩
  have H (i) : (dotProduct (F.cov i) v).natAbs ≤ h*h :=
    (dot_le _ _).trans (Nat.mul_le_mul ((F.cov_bound _).trans hF) hv)
  have H₁ := H p
  have H₂ := H j
  have H₃ := Nat.mul_le_mul H₁ H₂
  have H₄ : 1+T.size ≤ 2+3*(h*h)+(h*h)*(h*h) := by omega
  exact (F.weight_turn T hj).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left q H₄) hF).trans (Nat.le_add_left _ _))

include hF hv hp in
theorem isolate (J : Finset (Fin q)) (hJ : p ∉ J) :
    ∃ G : Frame q, G.weight ≤ pivotBound q h q ∧ (∀ i ∈ J, G.vec i = F.vec i) ∧
      dotProduct (G.cov p) v ≠ 0 ∧ ∀ i ∉ insert p J, dotProduct (G.cov i) v = 0 := by
  have H (t : ℕ) (ht : t ≤ q) :
      ∃ G : Frame q, G.weight ≤ pivotBound q h t ∧ (∀ i ∈ J, G.vec i = F.vec i) ∧
        dotProduct (G.cov p) v ≠ 0 ∧ ∀ i ∉ insert p J, i.val < t → dotProduct (G.cov i) v = 0 := by
    induction t with
    | zero => exact ⟨F,hF,fun _ _ => rfl,hp,fun _ _ he => (Nat.not_lt_zero _ he).elim⟩
    | succ t ih =>
      obtain ⟨G,hg,he,hn,hz⟩ := ih (by omega)
      let j : Fin q := ⟨t,by omega⟩
      by_cases hj : j ∈ insert p J
      · refine ⟨G,hg.trans (Nat.le_add_right _ _),he,hn,fun i hi hit => hz i hi ?_⟩
        have hne : i.val ≠ t := fun hev => hi (show i ∈ insert p J from (Fin.ext (show j.val = i.val from hev.symm)) ▸ hj)
        omega
      have h₁ : p ≠ j := fun hev => hj (hev ▸ Finset.mem_insert_self _ _)
      have h₂ : j ∉ J := fun hev => hj (Finset.mem_insert_of_mem hev)
      obtain ⟨T,hw,hn',hz'⟩ := G.bounded_turn v hg (hv.trans (le_pivotBound q h t)) p hn j h₁
      refine ⟨G.turn T h₁,hw,?_,hn',fun i hi hit => ?_⟩
      · intro i hi
        exact (G.vec_turn T h₁ (fun hei => hJ (hei ▸ hi)) (fun hei => h₂ (hei ▸ hi))).trans (he i hi)
      by_cases hij : i = j
      · rwa [hij]
      have hip : i ≠ p := fun hev => hi (by rw [hev]; exact Finset.mem_insert_self _ _)
      rw [G.cov_turn T h₁ hip hij]
      apply hz i hi
      have hne : i.val ≠ t := fun hev => hij (Fin.ext hev)
      omega
  obtain ⟨G,hg,he,hn,hz⟩ := H q le_rfl
  exact ⟨G,hg,he,hn,fun i hi => hz i hi i.isLt⟩

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
