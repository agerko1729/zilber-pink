import ZilberPink.SlopeMonodromyRepresentation

/-!
# One fiber suffices to attain minimal growth on every irreducible input
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem samples_mem (L : List B.X) {x : B.X} (hx : x ∈ L) :
    (samples W L).V.LocalHodgeRepresentation (W.freeze x).V := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact ((samples W L).V.directSum_quotient_right (W.freeze y).V
        ((samples W L).weight.trans (W.freeze y).weight.symm)).representation
    exact (add_sample W L y).representation.trans (ih h)

theorem samples_subset {L K : List B.X} (h : ∀ x ∈ L, x ∈ K) :
    (samples W K).V.LocalHodgeRepresentation (samples W L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons y L ih =>
    exact representation_pair (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (samples_mem W K (h y List.mem_cons_self))

theorem size_mono {L K : List B.X} (h : ∀ x ∈ L, x ∈ K) : size W L ≤ size W K := by
  rw [← samples_domain W L (whole B.X),← samples_domain W K (whole B.X)]
  exact (samples_subset W h).orbit_le _

theorem size_one (x : B.X) : size W [x] = W.V.pointOrbitRank x := by
  have h := (samples_mem W [x] List.mem_cons_self).orbit_le (point x)
  rw [Variation.domain_point,Variation.domain_point] at h
  have hz : size W [] = 0 := by
    apply Filtered.rank_eq_zero_of_le
    intro T _
    rw [Subsingleton.elim (α:=Mat 0) T 0]
    exact Submodule.zero_mem _
  have ht := gain_le W [] x
  rw [gain,hz,sub_zero] at ht
  exact le_antisymm ht (h.trans_eq (size_eq _ _ x).symm)

theorem gain_zero_of_mem {x : B.X} {L : List B.X} (hx : x ∈ L) : gain W L x = 0 := by
  have h : size W (x :: L) ≤ size W L :=
    size_mono W (fun _ hy => (List.mem_cons.mp hy).elim (fun he => he.symm ▸ hx) id)
  exact le_antisymm (sub_nonpos.mpr h) (gain_nonneg W L x)

theorem width_anti {K L : List B.X} (hq : (samples W L).V.LocalHodgeQuotient (samples W K).V)
    {S : Set B.X} (hs : S.Nonempty) : width W S L ≤ width W S K := by
  obtain ⟨x,hx,hg⟩ := width_attained W S hs L
  exact hg.symm.le.trans ((gain_anti W hq x).trans (gain_le_width W S K hx))

theorem width_eq_of_mem {Y : Subvariety B.X} {L : List B.X} {x : B.X} (hx : x ∈ (Y : Set B.X)) (hl : x ∈ L) :
    width W Y L = slope W Y := by
  apply le_antisymm _ (slope_le_width W Y Y.isIrreducible.1 L)
  obtain ⟨K,hK⟩ := slope_attained W Y Y.isIrreducible.1
  have hu := (width_anti W (add_list W L K) Y.isIrreducible.1).trans_eq hK
  have hm := gain_zero_of_mem W hl
  have hk := gain_zero_of_mem W (show x ∈ L ++ K from List.mem_append.mpr (Or.inl hl))
  have hr : (adjoin W (L ++ K)).V.LocalHodgeRepresentation (adjoin W L).V :=
    representation_plus (retain_list W L K).representation (Variation.LocalHodgeRepresentation.refl W.V)
  have he := hr.increment B.smooth (show point x ≤ Y from singleton_subset_iff.mpr hx)
  rw [Variation.domain_point,Variation.domain_point] at he
  rw [gain_eq] at hm hk
  rw [width_domain] at hu ⊢
  omega

theorem adjoin_domain {Y : Subvariety B.X} {L : List B.X} {x : B.X} (hx : x ∈ (Y : Set B.X)) (hl : x ∈ L) :
    (adjoin W L).V.data.a Y = size W L + slope W Y := by
  have h := width_eq_of_mem W hx hl
  rw [width_domain] at h
  omega

theorem width_one (Y : Subvariety B.X) {x : B.X} (hx : x ∈ (Y : Set B.X)) : width W Y [x] = slope W Y :=
  width_eq_of_mem W hx List.mem_cons_self

end
end ZilberPink.Coordinates.JointGrowth
