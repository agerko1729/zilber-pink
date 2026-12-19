import Mathlib.Data.Set.Card.Arithmetic
import ZilberPink.UFSection
import ZilberPink.UFCounting

/-!
# Uniform component estimates under a coordinate extension

Impose varying constraints on the tail coordinates. Off a fixed
exceptional polynomial, components project densely to tail
components. In the dependent case the degree of one equation
bounds the number over each tail component. The remaining terms
lie in a proper closed subset of the fixed source.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Set

variable {n : ℕ} {α : Type} {A : α → Set (Vec n)} {S : Set (Vec n)}

/-- A bound valid for every member of the family. -/
def UniformBound (A : α → Set (Vec n)) (S : Set (Vec n)) : Prop :=
  ∃ N : ℕ, ∀ a, (components (S ∩ A a)).ncard ≤ N

theorem UniformBound.of_components (hA : ∀ a, AffineZeroSet (A a)) (hS : AffineZeroSet S)
    (h : ∀ P ∈ components S, UniformBound A (locus P)) : UniformBound A S := by
  classical
  let C := components S
  letI : Fintype C := (finite_components S).fintype
  choose N hN using fun P : C => h P.val P.property
  refine ⟨∑ P : C, N P, fun a => ?_⟩
  let F := fun P : C => components (locus P.val ∩ A a)
  have hsub : components (S ∩ A a) ⊆ ⋃ P, F P := by
    intro Q hQ
    have h' := ((mem_components_iff (hS.inter (hA a))).mp hQ).1
    obtain ⟨P, hP, hle⟩ := exists_component_of_subset hS (h'.trans inter_subset_left)
    refine mem_iUnion.mpr ⟨⟨P, hP⟩, component_of_subset (hS.inter (hA a))
      ((AffineZeroSet.locus P).inter (hA a)) ?_ hQ ?_⟩
    · exact fun _ hy => ⟨((mem_components_iff hS).mp hP).1 hy.1, hy.2⟩
    · exact fun _ hy => ⟨locus_subset_iff.mpr hle hy, (h' hy).2⟩
  exact (ncard_le_ncard hsub (finite_iUnion fun _ => finite_components _)).trans
    ((ncard_iUnion_le_of_fintype F).trans (Finset.sum_le_sum fun P _ => hN P a))

private theorem count_good {P : Spec (n + 1)} {A : Set (Vec n)} (hA : AffineZeroSet A)
    {f : Polynomial (Pol n)} (hf : (finSuccEquiv ℂ n).symm f ∈ P.asIdeal)
    {d : Pol (n + 1)} (ht : ∀ Q ∈ components (locus P ∩ Fin.tail ⁻¹' A), d ∉ Q.asIdeal →
      tail Q ∈ components (locus (tail P) ∩ A) ∧ f.leadingCoeff ∉ (tail Q).asIdeal) :
    {Q ∈ components (locus P ∩ Fin.tail ⁻¹' A) | d ∉ Q.asIdeal}.ncard ≤
      (components (locus (tail P) ∩ A)).ncard * f.natDegree := by
  classical
  let C := components (locus (tail P) ∩ A)
  let B := {Q ∈ components (locus P ∩ Fin.tail ⁻¹' A) | d ∉ Q.asIdeal}
  letI : Fintype C := (finite_components _).fintype
  have hB : B.Finite := (finite_components _).subset fun _ h => h.1
  let F := fun T : C => {Q ∈ B | tail Q = T.val}
  have hfin (T : C) : (F T).Finite := hB.subset fun _ h => h.1
  have hsub : B ⊆ ⋃ T, F T := fun Q h =>
    mem_iUnion.mpr ⟨⟨tail Q, (ht Q h.1 h.2).1⟩, h, rfl⟩
  have hle (T : C) : (F T).ncard ≤ f.natDegree := by
    rcases (F T).eq_empty_or_nonempty with he | ⟨Q, ⟨hQ, hn⟩, he⟩
    · simp [he]
    have hl : f.leadingCoeff ∉ T.val.asIdeal := he ▸ (ht Q hQ hn).2
    rw [ncard_eq_toFinset_card _ (hfin T)]
    apply card_le_natDegree_of_tail _ T.val f
    · exact fun X hX Y hY => components_incomparable
        ((hfin T).mem_toFinset.mp hX).1.1 ((hfin T).mem_toFinset.mp hY).1.1
    · exact fun _ h => ((hfin T).mem_toFinset.mp h).2
    · exact hl
    · intro X hX
      have hc := ((mem_components_iff ((AffineZeroSet.locus P).inter (affineZeroSet_tail hA))).mp
        ((hfin T).mem_toFinset.mp hX).1.1).1
      exact locus_subset_iff.mp (hc.trans inter_subset_left) hf
  calc
    B.ncard ≤ (⋃ T, F T).ncard := ncard_le_ncard hsub (finite_iUnion hfin)
    _ ≤ ∑ T, (F T).ncard := ncard_iUnion_le_of_fintype F
    _ ≤ ∑ _ : C, f.natDegree := Finset.sum_le_sum fun i _ => hle i
    _ = C.ncard * f.natDegree := by simp [fintypeCard_eq_ncard]

/-- Adding a free fiber coordinate preserves uniform boundedness
of the component counts for intersections with any fixed zero set. -/
theorem uniformBound_tail (hA : ∀ a, AffineZeroSet (A a))
    (h : ∀ T, AffineZeroSet T → UniformBound A T) {S : Set (Vec (n + 1))} (hS : AffineZeroSet S) :
    UniformBound (fun a => Fin.tail ⁻¹' A a) S := by
  let B : α → Set (Vec (n + 1)) := fun a => Fin.tail ⁻¹' A a
  have hB (a) : AffineZeroSet (B a) := affineZeroSet_tail (hA a)
  have hw : WellFounded (fun P Q : Spec (n + 1) => Q.asIdeal < P.asIdeal) :=
    InvImage.wf PrimeSpectrum.asIdeal wellFounded_gt
  suffices ∀ P : Spec (n + 1), UniformBound B (locus P) from
    UniformBound.of_components hB hS (fun P _ => this P)
  intro P
  induction P using hw.induction with
  | h P ih =>
    obtain ⟨N, hN⟩ := h _ (AffineZeroSet.locus (tail P))
    rcases step P with hfree | ⟨f, hf, hl, _, _⟩
    · refine ⟨N, fun a => ?_⟩
      have hc := finite_components (locus (tail P) ∩ A a)
      exact (ncard_le_ncard (components_of_free P (hA a) hfree) (hc.image extend)).trans
        ((ncard_image_le hc).trans (hN a))
    obtain ⟨d, hd, ht⟩ := exists_tail_test P
    let L := (finSuccEquiv ℂ n).symm (Polynomial.C f.leadingCoeff)
    let p := d * L
    have hp : p ∉ P.asIdeal := P.isPrime.mul_notMem hd hl
    let T := locus P ∩ {x | eval x p = 0}
    have hT : AffineZeroSet T := (AffineZeroSet.locus P).inter (fun _ hn => ⟨p, hn, fun _ h => h⟩)
    have hb : UniformBound B T := by
      refine UniformBound.of_components hB hT fun Q hQ => ?_
      have h' := ((mem_components_iff hT).mp hQ).1
      have hm : p ∈ Q.asIdeal := (mem_prime_iff _ _).mpr fun _ hx => (h' hx).2
      exact ih Q (lt_iff_le_not_ge.mpr
        ⟨locus_subset_iff.mp (h'.trans inter_subset_left), fun hle => hp (hle hm)⟩)
    obtain ⟨M, hM⟩ := hb
    refine ⟨N * f.natDegree + M, fun a => ?_⟩
    let C := components (locus P ∩ B a)
    let U := {Q ∈ C | p ∉ Q.asIdeal}
    have hU : U.ncard ≤ N * f.natDegree := by
      refine (count_good (hA a) hf (d := p) ?_).trans (Nat.mul_le_mul_right _ (hN a))
      intro Q hQ hn
      exact ⟨ht (hA a) hQ (fun hd => hn (Q.asIdeal.mul_mem_right _ hd)),
        fun hl => hn (Q.asIdeal.mul_mem_left _ (show L ∈ Q.asIdeal from hl))⟩
    have hc := (AffineZeroSet.locus P).inter (hB a)
    have hsub : C ⊆ U ∪ components (T ∩ B a) := by
      intro Q hQ
      by_cases hp : p ∈ Q.asIdeal
      · have h' := ((mem_components_iff hc).mp hQ).1
        exact Or.inr (component_of_subset hc (hT.inter (hB a))
          (fun _ hy => ⟨hy.1.1, hy.2⟩) hQ (fun _ hy => ⟨⟨(h' hy).1, hy p hp⟩, (h' hy).2⟩))
      · exact Or.inl ⟨hQ, hp⟩
    have hfin : U.Finite := (finite_components _).subset fun _ h => h.1
    exact (ncard_le_ncard hsub (hfin.union (finite_components _))).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add hU (hM a)))

end ZilberPink.PrimeChart
