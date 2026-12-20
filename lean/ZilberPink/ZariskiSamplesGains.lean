import ZilberPink.ZariskiSamplesGeneric
import ZilberPink.ZariskiSamplesSelect

/-!
# Equal joint orbit increments on every finite subsequence
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set Function ZariskiSamples WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem samples_sublist {K L : List B.X} (h : K.Sublist L) :
    (samples W L).V.LocalHodgeQuotient (samples W K).V := by
  induction h with
  | slnil => exact Variation.LocalHodgeQuotient.refl _
  | cons x _ ih => exact (add_sample W _ x).trans ih
  | cons_cons x _ ih =>
    exact quotient_plus ih (Variation.LocalHodgeQuotient.refl (W.freeze x).V)

/-- Every finite subsequence contributes exactly its length
times the same integer to the dimension after the initial list. -/
def EqualGains (L : List B.X) (a : ℕ → B.X) (t : ℤ) : Prop :=
  ∀ (n : ℕ) (K : List B.X), K.Sublist (initial a n) → size W (K ++ L) = size W L + (K.length:ℤ) * t

theorem equalGains_of_bounds {L : List B.X} {a : ℕ → B.X} {t : ℤ}
    (h₁ : ∀ n, gain W L (a n) ≤ t) (h₂ : ∀ n, t ≤ gain W (initial a n ++ L) (a n)) :
    EqualGains W L a t := by
  intro n
  induction n with
  | zero =>
    intro K hk
    have : K = [] := List.sublist_nil.mp hk
    simp [this]
  | succ n ih =>
    intro K hk
    change K.Sublist (a n :: initial a n) at hk
    cases hk with
    | cons _ h => exact ih _ h
    | @cons_cons J _ _ h =>
      have he := ih J h
      have hu := (gain_anti W (add_list W J L) (a n)).trans (h₁ n)
      have hl := (h₂ n).trans (gain_anti W (samples_sublist W (h.append (List.Sublist.refl L))) (a n))
      unfold gain at hu hl
      simp only [List.cons_append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega

theorem gain_of_equalGains {L : List B.X} {a : ℕ → B.X} {t : ℤ} (he : EqualGains W L a t) (n : ℕ) :
    gain W L (a n) = t := by
  have h := he (n+1) [a n] (List.singleton_sublist.mpr (initial_mem a (Nat.lt_succ_self n)))
  change size W (a n :: L) = size W L + 1 * t at h
  unfold gain
  omega

theorem exists_equalGains {Y : Subvariety B.X} {S : Set B.X} (hY : (Y : Set B.X).Infinite)
    (hS : S ⊆ (Y : Set B.X)) (hs : (Y : Set B.X) ⊆ closure S) :
    ∃ (L : List B.X) (a : ℕ → B.X) (t : ℤ), (∀ x ∈ L, x ∈ S) ∧ range a ⊆ S ∧ Injective a ∧
      Generic Y a ∧ EqualGains W L a t ∧ 0 ≤ t ∧ t ≤ slope W S := by
  obtain ⟨T,hT,hc,hd,hm⟩ := exists_minimal_slope W hs
  have hn := nonempty_of_dense hd
  obtain ⟨L,hL,he⟩ := attained_inside W T hn
  obtain ⟨a,hi,ha,hg⟩ := exists_generic hc (hT.trans hS) hY (fun K x => slope W T ≤ gain W (K ++ L) x)
    (fun K => dense_gain W hd hm (K ++ L))
  refine ⟨L,a,slope W T,fun x hx => hT (hL x hx),?_,hi,ha,?_,slope_nonneg W T hn,slope_mono W T hn hT⟩
  · rintro _ ⟨n,rfl⟩
    exact hT (hg n).1
  exact equalGains_of_bounds W (fun n => (gain_le_width W T L (hg n).1).trans_eq he) (fun n => (hg n).2)

end
end ZilberPink.Coordinates.JointGrowth
