import ZilberPink.BFList
import ZilberPink.ModelConjugation.Filling
import ZilberPink.PairLossRank

/-!
# Adjoining a variation of period dimension zero

Choose an auxiliary stationary regular source minimizing the remaining
contribution of the given stationary system. Its derived Lie algebra
has finitely many ideals. One sample per ideal then suffices to recover
the joint rank from regular sources.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set WeightedVariation PairGain
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w
local notation "E" => whole B.X

private theorem still_rank (C : W) (hc : C.V.data.p E = 0) (x : B.X) :
    C.V.pointOrbitRank x = C.V.data.a E := by
  rw [← C.V.domain_point]
  exact C.V.domain_eq_smooth B.smooth (le_whole _) (C.V.group_eq_of_period_zero_smooth B.smooth hc (le_whole _))

private theorem still_plus (C D : W) (hc : C.V.data.p E = 0) (hd : D.V.data.p E = 0) :
    (C.plus D).V.data.p E = 0 := by rw [ShortPower.period_plus_fixed C D hd,hc]

private def increment (U C : W) (x : B.X) := (U.plus C).V.pointOrbitRank x - C.V.pointOrbitRank x

private theorem swap_rank (U V : W) (x : B.X) :
    (U.plus V).V.pointOrbitRank x = (V.plus U).V.pointOrbitRank x := by
  have h := V.V.directSum_rank_comm U.V (U.weight.trans V.weight.symm) (point x)
  rwa [Variation.domain_point,Variation.domain_point] at h

private theorem inc_anti (H U T : W) (x : B.X)
    (h : restriction H U x ≤ restriction H T x) : increment H U x ≤ increment H T x := by
  unfold increment
  rw [rank_restriction,rank_restriction]
  exact Filtered.rank_mono _ h

/-- Equal filtered ranks of nested derived ideals stay equal after
intersection with the ideal for any third system. -/
private theorem inc_equal (H U T C : W) (x : B.X)
    (hle : restriction H U x ≤ restriction H T x) (he : increment H U x = increment H T x) :
    increment H (U.plus C) x = increment H (T.plus C) x := by
  have h := inc_anti H (U.plus C) (T.plus C) x
    (by rw [restriction_plus,restriction_plus]; exact inf_le_inf_right _ hle)
  have hr := Filtered.rank_mono (parabolicSpace H.V.label (H.V.H x x))
    (sup_le_sup_right hle (restriction H C x))
  have hu := PairLoss.point_identity H U C x
  have ht := PairLoss.point_identity H T C x
  unfold increment at he h ⊢
  omega

private theorem inc_shared (H U T C : W) (x : B.X)
    (hu : increment H (U.plus T) x = increment H U x)
    (ht : increment H (U.plus T) x = increment H T x) :
    increment H (U.plus C) x = increment H (T.plus C) x :=
  (inc_equal H (U.plus T) U C x (by rw [restriction_plus]; exact inf_le_left) hu).symm.trans
    (inc_equal H (U.plus T) T C x (by rw [restriction_plus]; exact inf_le_right) ht)

private theorem inc_still (C T : W) (hc : C.V.data.p E = 0) (ht : T.V.data.p E = 0) (x z : B.X) :
    increment C T x = increment C T z := by
  unfold increment
  simp only [still_rank T ht,still_rank (C.plus T) (still_plus C T hc ht)]

/-- Minimize the independent rank of the given stationary system by
adjoining a stationary regular source. No further sampled fiber of
a regular source lowers the resulting independent rank. -/
private theorem exists_min_source (C : W) (hc : C.V.data.p E = 0) (z : B.X) :
    ∃ H : W, RegularSource (B := B) H ∧ H.V.data.p E = 0 ∧
      ∀ U : W, RegularSource (B := B) U → ∀ x, increment C (H.plus U) x = increment C H z := by
  let s : Set W := {T | RegularSource (B := B) T ∧ T.V.data.p E = 0}
  have hn : s.Nonempty := ⟨_,regularSource_sum (B := B) [] (by simp),JointGrowth.samples_period C [] _⟩
  let f (T : W) := increment C T z
  have hb : BddBelow (f '' s) := by
    refine ⟨0,?_⟩
    rintro _ ⟨T,_,rfl⟩
    unfold f increment
    rw [rank_restriction]
    exact Filtered.rank_nonneg _ _
  obtain ⟨H,hH,he⟩ := Int.csInf_mem (hn.image f) hb
  refine ⟨H,hH.1,hH.2,fun U hu x => le_antisymm ?_ ?_⟩
  · rw [←inc_still C H hc hH.2 x z]
    exact inc_anti C (H.plus U) H x (by rw [restriction_plus]; exact inf_le_left)
  let T := H.plus (U.freeze x)
  have ht : T ∈ s := ⟨hH.1.plus (hu.freeze x),still_plus _ _ hH.2 (ShortPower.period_freeze U x E)⟩
  change f H ≤ increment C T x
  rw [inc_still C T hc ht.2 x z,he]
  exact csInf_le hb (mem_image_of_mem f ht)

/-- A finite set of ranks of regular sources determines the joint
rank even when the stationary system does not come from such a source. -/
theorem RegularSource.adjoin_still {U C : W} (hu : RegularSource (B := B) U) (hc : C.V.data.p E = 0) :
    DomainInvariant (B := B) (U.plus C).V := by
  let z := Classical.arbitrary B.X
  obtain ⟨H,hH,hs,hm⟩ := exists_min_source C hc z
  have he (x : B.X) : (U.plus C).V.pointOrbitRank x =
      (H.plus U).V.pointOrbitRank x + increment C H z - increment H (U.plus C) x := by
    have h := hm U hu x
    unfold increment at h ⊢
    rw [swap_rank C (H.plus U),plus_assoc] at h
    omega
  let K := fun x => restriction H (U.freeze x) z
  let I := range K
  haveI : Finite I := ((finite_range_restriction H z).subset (show I ⊆ _ from by
    rintro _ ⟨x,rfl⟩;exact ⟨U.freeze x,rfl⟩)).to_subtype
  let T (i : I) := U.freeze i.property.choose
  have ht (i : I) : (T i).V.data.p E = 0 := ShortPower.period_freeze _ _ _
  have matchTest (x : B.X) : ∃ i : I, increment H (U.plus (T i)) x = increment H U x ∧
      increment H (U.plus (T i)) x = increment H (T i) x := by
    let i : I := ⟨_,mem_range_self x⟩
    let P := U.freeze x
    have hP := ShortPower.period_freeze U x E
    have hk : restriction H (T i) z = restriction H P z := i.property.choose_spec
    refine ⟨i,?_⟩
    change increment H (P.plus (T i)) x = increment H P x ∧
      increment H (P.plus (T i)) x = increment H (T i) x
    rw [inc_still H P hs hP x z,inc_still H (T i) hs (ht i) x z,
      inc_still H (P.plus (T i)) hs (still_plus _ _ hP (ht i)) x z]
    simp only [increment,rank_restriction,restriction_plus,hk,inf_idem,and_self]
  let R : Option I → W := fun i => i.elim U (fun j => U.plus (T j))
  have hR (i : Option I) : RegularSource (B := B) (R i) := by
    cases i with
    | none => exact hu
    | some j => exact hu.plus (hu.freeze _)
  let b (i : Option I) (σ : ℂ ≃+* ℂ) := ∀ (A : Action B σ) x,
    (H.plus (R i)).V.pointOrbitRank (A.e x) = (H.plus (R i)).V.pointOrbitRank x ∧
      increment H (R i) (A.e x) = increment H (R i) x
  have hb : ∀ i, ∃ S : Finset ℂ, ∀ σ, Fix σ S → b i σ := by
    intro i
    obtain ⟨P,hP⟩ := (hR i).invariant
    obtain ⟨Q,hQ⟩ := (hH.plus (hR i)).invariant
    refine ⟨P ∪ Q,fun σ hσ A x => ?_⟩
    have hl := hP σ (hσ.mono Finset.subset_union_left) A (point x)
    have hr := hQ σ (hσ.mono Finset.subset_union_right) A (point x)
    simp only [A.point,Variation.domain_point] at hl hr
    exact ⟨hr,congrArg₂ (· - ·) hr hl⟩
  obtain ⟨S,hS⟩ := parameters_all hb
  refine domainInvariant_of_points ⟨S,fun σ hσ A x => ?_⟩
  obtain ⟨i,h₁,h₂⟩ := matchTest x
  let y := A.e x
  have hr₁ := hS σ hσ none A x
  have hr₂ := (hS σ hσ (some i) A x).2
  have h₃ : increment H (U.plus (T i)) y = increment H U y := hr₂.trans (h₁.trans hr₁.2.symm)
  have h₄ : increment H (U.plus (T i)) y = increment H (T i) y :=
    hr₂.trans (h₂.trans (inc_still H (T i) hs (ht i) x y))
  change (U.plus C).V.pointOrbitRank y ≤ _
  rw [he,he,inc_shared H U (T i) C x h₁ h₂,inc_shared H U (T i) C y h₃ h₄,
    inc_still H ((T i).plus C) hs (still_plus _ _ (ht i) hc) x y,
    show (H.plus U).V.pointOrbitRank y = (H.plus U).V.pointOrbitRank x from hr₁.1]

private theorem still_sum (L : List W) (h : ∀ U ∈ L, U.V.data.p E = 0) :
    (sum L).V.data.p E = 0 := by
  induction L with
  | nil => exact JointGrowth.samples_period (empty B.M w) [] _
  | cons U L ih =>
    exact still_plus U (sum L) (h U (List.mem_cons_self ..)) (ih fun V hv => h V (List.mem_cons_of_mem _ hv))

private theorem list_le {L K : List W} (h : ∀ U ∈ L, U ∈ K) (Y : Subvariety B.X) :
    (sum L).V.data.a Y ≤ (sum K).V.data.a Y :=
  (representation_sum L (fun U hu => (quotient_of_mem (h U hu)).representation)).orbit_le Y

/-- Individual filling sources may have correlated periods on the
common base. Stationary summands are unrestricted. -/
theorem invariant_source_sum (L : List W)
    (h : ∀ U ∈ L, U.V.data.p E ≠ 0 → RegularSource (B := B) U) :
    DomainInvariant (B := B) (sum L).V := by
  let M := L.filter (fun U => U.V.data.p E ≠ 0)
  let C := L.filter (fun U => U.V.data.p E = 0)
  have hm := regularSource_sum M (fun U hu => h U (List.mem_filter.mp hu).1
    (of_decide_eq_true (List.mem_filter.mp hu).2))
  have hc := still_sum C (fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2)
  have he (U : W) : U ∈ L ↔ U ∈ M ++ C := by
    by_cases hp : U.V.data.p E = 0 <;> simp [M,C,hp]
  have hr : (sum L).V.data.a = (sum (M ++ C)).V.data.a :=
    funext fun Y => le_antisymm (list_le (fun U => (he U).mp) Y) (list_le (fun U => (he U).mpr) Y)
  change Invariant (B := B) (sum L).V.data.a
  rw [hr,sum_append]
  exact hm.adjoin_still hc

end
end ZilberPink.Coordinates.ModelConjugation
