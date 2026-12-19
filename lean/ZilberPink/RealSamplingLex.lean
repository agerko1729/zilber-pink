import ZilberPink.RealSamplingCritical

/-!
# Lexicographic maximization on real pieces of low loci
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}

def LexMax (S : Set (Vec n)) (x : Vec n) : Prop :=
  ∀ i : Fin n, ∀ y ∈ S, (∀ j < i, y j = x j) → (y i).re ≤ (x i).re

theorem exists_lexMax {S : Set (Vec n)} (h : IsCompact S) (hs : S.Nonempty) :
    ∃ x ∈ S, LexMax S x := by
  have he (k : ℕ) (hk : k ≤ n) :
      ∃ x ∈ S, ∀ i : Fin n, i.val < k → ∀ y ∈ S, (∀ j < i, y j = x j) → (y i).re ≤ (x i).re := by
    induction k with
    | zero =>
      obtain ⟨x,hx⟩ := hs
      exact ⟨x,hx,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨x,hx,hm⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      let T := {y : Vec n | ∀ j < i, y j = x j}
      have hc : IsClosed T := by
        simp only [T,Set.setOf_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply j) continuous_const
      have ht : (S ∩ T).Nonempty := ⟨x,hx,fun _ _ => rfl⟩
      have hf : Continuous (fun y : Vec n => (y i).re) := Complex.continuous_re.comp (continuous_apply i)
      obtain ⟨z,⟨hz,hzx⟩,hh⟩ := (h.inter_right hc).exists_isMaxOn ht hf.continuousOn
      refine ⟨z,hz,fun l hl y hy he => ?_⟩
      have hi : l ≤ i := (show l.val ≤ k by omega)
      rcases hi.eq_or_lt with rfl | hi
      · exact hh ⟨hy,fun j hj => (he j hj).trans (hzx j hj)⟩
      rw [hzx l hi]
      exact hm l hi y hy (fun j hj => (he j hj).trans (hzx j (hj.trans hi)))
  obtain ⟨x,hx,hm⟩ := he n le_rfl
  exact ⟨x,hx,fun i => hm i i.isLt⟩

def ContainsRealGerm (N : MaximalSystem L u x) (S : ℕ → Set (Vec n)) : Prop :=
  ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a),
    w ∈ PrimeChart.locus (N.prime a) → star w = w → w ∈ S a

theorem singleton_of_lexMax (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ᶠ a in (L : Filter ℕ), star (x a) = x a) (h : ContainsRealGerm N S)
    (hm : ∀ᶠ a in (L : Filter ℕ), LexMax (S a) (x a)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w = x a := by
  have hi (i : Fin n) : ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w i = x a i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply N.constant_of_real_max hu hx i
      have hh (j : Fin n) : ∀ᶠ a in (L : Filter ℕ), j < i → ∀ w ∈ PrimeChart.locus (N.prime a), w j = x a j := by
        by_cases he : j < i
        · exact (ih j he).mono fun _ h _ => h
        exact .of_forall fun _ h => (he h).elim
      filter_upwards [h,hm,eventually_all.mpr hh] with a h hm hh
      filter_upwards [h] with w h hw hr
      exact hm i w (h hw hr) (fun j hj => hh j hj w hw)
  filter_upwards [eventually_all.mpr hi] with a h w hw
  exact funext fun i => h i w hw

end
end ZilberPink.Precision.RealSampling
