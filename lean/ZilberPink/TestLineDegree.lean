import ZilberPink.PeriodRationalSums

/-!
# Uniform degree bounds when specializing one variable
-/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

private theorem degree (p : Poly (I ⊕ Unit)) :
    ∃ d : ℕ, ∀ x : I → ℂ, ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧
      ∀ t, eval (Sum.elim x (fun _ => t)) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ => ⟨Polynomial.C c,by simp,by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨k,hk⟩ := hq
    refine ⟨max d k,fun x => ?_⟩
    obtain ⟨f,hf,he⟩ := hd x
    obtain ⟨g,hg,hu⟩ := hk x
    exact ⟨f+g,(Polynomial.natDegree_add_le _ _).trans (max_le_max hf hg),by simp [he,hu]⟩
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun x => ?_⟩
    obtain ⟨f,hf,he⟩ := hd x
    let g : Polynomial ℂ := Sum.elim (fun a => Polynomial.C (x a)) (fun _ => Polynomial.X) i
    have hg : g.natDegree ≤ 1 := by cases i <;> simp [g]
    exact ⟨f*g,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg),by cases i <;> simp [g,he]⟩

theorem line_zeros (P : Finset (Poly (I ⊕ Unit))) :
    ∃ d : ℕ, ∀ x : I → ℂ, ∃ E : Finset ℂ, E.card ≤ d ∧ ∀ p ∈ P, ∀ t ∉ E, ∀ u ∉ E,
      (eval (Sum.elim x (fun _ => t)) p = 0 ↔ eval (Sum.elim x (fun _ => u)) p = 0) := by
  classical
  choose d q hq he using fun p : Poly (I ⊕ Unit) => degree p
  refine ⟨∑ p ∈ P, d p,fun x => ?_⟩
  let R := fun p => (q p x).roots.toFinset
  have hc (p) : (R p).card ≤ d p :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hq p x))
  refine ⟨P.biUnion R,Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => hc p),?_⟩
  intro p hp t ht u hu
  rw [he,he]
  by_cases h : q p x = 0
  · simp [h]
  have hn (s : ℂ) (hs : s ∉ P.biUnion R) : (q p x).eval s ≠ 0 := fun hv =>
    hs (Finset.mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr hv)⟩)
  exact iff_of_false (hn t ht) (hn u hu)
end
end ZilberPink.AffineTest
