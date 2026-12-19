import ZilberPink.ABIRatio
import ZilberPink.GapDirections
import ZilberPink.ZOResidue

/-!
# Comparing ranks of finite rational tests on two residue representatives
-/

namespace ZilberPink.Precision.JetFamily

open Filter Coordinates MvPolynomial Separation

variable {β I J : Type} {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : Locus.MaximalSystem L u x) (M : Locus.MaximalSystem L u y) (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : N.prime =ᶠ[(L : Filter ℕ)] M.prime) {a : β → ℕ} {v : β → Vec n}

include hu he in
theorem zero_iff {p : ℕ → JetRing n} (hp : LowHeight L u p) :
    ∀ᶠ k in (L : Filter ℕ), eval (x k) (p k) = 0 ↔ eval (y k) (p k) = 0 := by
  have h : (∀ᶠ k in (L : Filter ℕ), eval (x k) (p k) = 0) ↔ ∀ᶠ k in (L : Filter ℕ), eval (y k) (p k) = 0 := by
    rw [← N.low_iff hu hp,← M.low_iff hu hp]
    exact eventually_congr (he.mono fun _ h => by rw [h])
  by_cases hx : ∀ᶠ k in (L : Filter ℕ), eval (x k) (p k) = 0
  · filter_upwards [hx,h.mp hx] with k h₁ h₂
    exact iff_of_true h₁ h₂
  filter_upwards [Ultrafilter.eventually_not.mpr hx,Ultrafilter.eventually_not.mpr (mt h.mpr hx)] with k h₁ h₂
  exact iff_of_false h₁ h₂

include hu he in
theorem ratio_zero_iff {f : β → ℂ} (hf : Ratio L u a v f) :
    ∀ᶠ k in (L : Filter ℕ), ∀ b c, a b = k → a c = k → v b = x k → v c = y k → (f b = 0 ↔ f c = 0) := by
  obtain ⟨p,q,hp,_,h⟩ := hf
  filter_upwards [zero_iff N M hu he hp] with k h' b c hb hc hv hw
  rw [(h b).2,(h c).2,div_eq_zero_iff,div_eq_zero_iff,or_iff_left (h b).1,or_iff_left (h c).1,hb,hc,hv,hw]
  exact h'

variable [Fintype I] [Fintype J]

private theorem rank_le {A B : Matrix I J ℂ}
    (he : ∀ (d : Fin (Fintype.card I + 1)) (s : Fin d.val → I) (t : Fin d.val → J),
      (B.submatrix s t).det = 0 → (A.submatrix s t).det = 0) : A.rank ≤ B.rank := by
  obtain ⟨s,t,h⟩ := MinorCorrection.exists_fullRank_minor A
  have hn := mt (he ⟨A.rank,Nat.lt_succ_of_le A.rank_le_card_height⟩ s t) h
  have hh : (B.submatrix s t).rank = A.rank := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero hn).rank_matrix
  exact hh.ge.trans (B.rank_submatrix_le s t)

include hu he in
theorem rank_eq {A : β → Matrix I J ℂ} (hA : ∀ i j, Ratio L u a v (fun b => A b i j)) :
    ∀ᶠ k in (L : Filter ℕ), ∀ b c, a b = k → a c = k → v b = x k → v c = y k → (A b).rank = (A c).rank := by
  have h (d : Fin (Fintype.card I + 1)) (s : Fin d.val → I) (t : Fin d.val → J) :=
    ratio_zero_iff N M hu he (Ratio.det (A := fun b => (A b).submatrix s t) hu (fun i j => hA (s i) (t j)))
  filter_upwards [eventually_all.mpr fun d => eventually_all.mpr fun s => eventually_all.mpr (h d s)]
    with k h b c hb hc hv hw
  exact le_antisymm (rank_le fun d s t => (h d s t b c hb hc hv hw).mpr)
    (rank_le fun d s t => (h d s t b c hb hc hv hw).mp)

end ZilberPink.Precision.JetFamily
