import ZilberPink.PairGainBound

/-!
# Generic sequences with a common affine dimension formula

Every nonempty finite subsequence has the same initial
orbit rank and the same incremental rank for each
subsequent point. No auxiliary frozen fibers are needed.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set Function ZariskiSamples
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

def AffineRanks (a : ℕ → B.X) (c t : ℤ) : Prop :=
  ∀ (n : ℕ) (K : List B.X), K.Sublist (initial a n) → K ≠ [] → size W K = c + ((K.length:ℤ) - 1) * t

private theorem initial_in {a : ℕ → B.X} {S : Set B.X} (h : ∀ n, a n ∈ S) (n : ℕ) : ∀ x ∈ initial a n, x ∈ S := by
  induction n with
  | zero => simp [initial]
  | succ n ih => exact List.forall_mem_cons.mpr ⟨h n,ih⟩

theorem affineRanks_of_bounds {S : Set B.X} {a : ℕ → B.X} {c t : ℤ} (ha : ∀ n, a n ∈ S)
    (hc : ∀ n, W.V.pointOrbitRank (a n) = c) (hp : ∀ x ∈ S, ∀ y ∈ S, gain W [x] y ≤ t)
    (hg : ∀ n, t ≤ gain W (initial a n) (a n)) : AffineRanks W a c t := by
  intro n
  induction n with
  | zero =>
    intro K hk hn
    exact (hn (List.sublist_nil.mp hk)).elim
  | succ n ih =>
    intro K hk hn
    change K.Sublist (a n :: initial a n) at hk
    cases hk with
    | cons _ h => exact ih _ h hn
    | @cons_cons J _ _ h =>
      by_cases he : J = []
      · subst J
        rw [size_one,hc]
        simp
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil J he
      have ht := ih J h he
      have hl := (hg n).trans (gain_anti W (samples_sublist W h) (a n))
      have hu := (gain_anti W (samples_sublist W (List.singleton_sublist.mpr hx)) (a n)).trans
        (hp x (initial_in ha n x (h.subset hx)) _ (ha n))
      unfold gain at hl hu
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      rw [sub_mul,one_mul] at ht
      omega

theorem finite_range_pointOrbitRank : (range W.V.pointOrbitRank).Finite :=
  (finite_Icc 0 (W.V.data.a (whole B.X))).subset (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Filtered.rank_nonneg _ _,(W.V.domain_isGreatest _).2 ⟨x,mem_univ _,rfl⟩⟩)

theorem exists_affineRanks {Y : Subvariety B.X} {S : Set B.X} (hY : (Y : Set B.X).Infinite)
    (hS : S ⊆ (Y : Set B.X)) (hs : (Y : Set B.X) ⊆ closure S) :
    ∃ (a : ℕ → B.X) (c t : ℤ), range a ⊆ S ∧ Injective a ∧ Generic Y a ∧ AffineRanks W a c t ∧
      0 ≤ t ∧ t ≤ slope W S := by
  obtain ⟨U,hU,hc,hd,hm⟩ := exists_minimal_slope W hs
  obtain ⟨T,hT,hT',ht⟩ := dense_pair_bound W hd
  obtain ⟨R,hR,hR',hr⟩ := dense_same_value hT' _ (finite_range_pointOrbitRank W)
  have hu := hR.trans hT
  have hk : slope W R = slope W U := le_antisymm (slope_mono W R (nonempty_of_dense hR') hu) (hm _ hu hR')
  have hh : ∀ V ⊆ R, (Y : Set B.X) ⊆ closure V → slope W R ≤ slope W V :=
    fun V hv hV => hk.le.trans (hm V (hv.trans hu) hV)
  obtain ⟨a,hi,ha,hg⟩ := exists_generic (hc.mono hu) ((hu.trans hU).trans hS) hY
    (fun K x => slope W R ≤ gain W K x) (dense_gain W hR' hh)
  refine ⟨a,W.V.pointOrbitRank (a 0),slope W R,range_subset_iff.mpr (fun n => hU (hu (hg n).1)),
    hi,ha,?_,slope_nonneg W R (nonempty_of_dense hR'),slope_mono W R (nonempty_of_dense hR') (hu.trans hU)⟩
  exact affineRanks_of_bounds W (fun n => (hg n).1) (fun n => hr _ (hg n).1 _ (hg 0).1)
    (fun x hx y hy => (ht x (hR hx) y (hR hy)).trans_eq hk.symm) (fun n => (hg n).2)

theorem gain_of_affineRanks {a : ℕ → B.X} {c t : ℤ} (h : AffineRanks W a c t) {n m : ℕ} (hm : m < n) :
    gain W [a m] (a n) = t := by
  have hv : [a m].Sublist (initial a n) := List.singleton_sublist.mpr (initial_mem a hm)
  have hb := h n [a m] hv (by simp)
  have ha := h (n+1) [a n,a m] (hv.cons_cons _) (by simp)
  unfold gain
  rw [ha,hb]
  simp

end
end ZilberPink.Coordinates.JointGrowth
