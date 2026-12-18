import Mathlib.RingTheory.Nullstellensatz
import ZilberPink.WordTuple

/-!
# Primality of the product graph

Two polynomials that are each nonzero somewhere on the graph
are simultaneously nonzero there. Specializing all but one
factor at a time makes their two witnesses agree.
-/

namespace ZilberPink.Coordinates.MatrixWords.ProductGraph

open Function

variable {r n : ℕ} {G : Fin n → Set (Mat r)}

private theorem specialize (T : Fin n → Mat r) (i : Fin n) (p : MvPolynomial (Index r n) ℂ) :
    ∃ q : Pol r, ∀ B, eval B q = MvPolynomial.aeval (graph (update T i B)) p := by
  let S : Fin n → Matrix (Fin r) (Fin r) (Pol r) :=
    fun j s t => if j = i then MvPolynomial.X (s, t) else MvPolynomial.C (T j s t)
  refine ⟨MvPolynomial.aeval (graph S) p, fun B => ?_⟩
  let φ := MvPolynomial.aeval (R := ℂ) (fun ij : Fin r × Fin r => B ij.1 ij.2)
  have he : (fun j => (S j).map φ.toRingHom) = update T i B := by
    funext j
    by_cases h : j = i
    · subst j
      rw [update_self]
      ext s t
      simp [S, φ]
    · rw [update_of_ne h]
      ext s t
      simp [S, φ, h]
  have hg : (fun j => φ (graph S j)) = graph (update T i B) :=
    (graph_map φ.toRingHom S).trans (congrArg graph he)
  have h := MvPolynomial.comp_aeval_apply (graph S) φ p
  rw [hg] at h
  simpa only [φ, MvPolynomial.aeval_eq_eval, eval] using h

private theorem update_mem {T : Fin n → Mat r} (hT : ∀ i, T i ∈ G i)
    {i : Fin n} {B : Mat r} (hB : B ∈ G i) : ∀ j, update T i B j ∈ G j := by
  intro j
  by_cases h : j = i
  · subst j
    rwa [update_self]
  · rw [update_of_ne h]
    exact hT j

private theorem common_tuple (hp : ∀ i, (vanishing (G i)).IsPrime) {p q : MvPolynomial (Index r n) ℂ}
    {A B : Fin n → Mat r} (hA : ∀ i, A i ∈ G i) (hB : ∀ i, B i ∈ G i)
    (ha : MvPolynomial.aeval (graph A) p ≠ 0) (hb : MvPolynomial.aeval (graph B) q ≠ 0) :
    ∃ T : Fin n → Mat r, (∀ i, T i ∈ G i) ∧
      MvPolynomial.aeval (graph T) p ≠ 0 ∧ MvPolynomial.aeval (graph T) q ≠ 0 := by
  have aux (s : Finset (Fin n)) :
      ∃ T U : Fin n → Mat r, (∀ i, T i ∈ G i) ∧ (∀ i, U i ∈ G i) ∧
        MvPolynomial.aeval (graph T) p ≠ 0 ∧ MvPolynomial.aeval (graph U) q ≠ 0 ∧
        ∀ i ∈ s, T i = U i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A, B, hA, hB, ha, hb, by simp⟩
    | insert i s hi ih =>
      obtain ⟨T, U, hT, hU, ht, hu, he⟩ := ih
      obtain ⟨f, hf⟩ := specialize T i p
      obtain ⟨g, hg⟩ := specialize U i q
      have h₁ : eval (T i) f ≠ 0 := by rwa [hf, update_eq_self]
      have h₂ : eval (U i) g ≠ 0 := by rwa [hg, update_eq_self]
      obtain ⟨C, hC, hc, hd⟩ := common_point (hp i) (hT i) (hU i) h₁ h₂
      refine ⟨update T i C, update U i C, update_mem hT hC, update_mem hU hC,
        (hf C) ▸ hc, (hg C) ▸ hd, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [update_self, update_self]
      · have hn : j ≠ i := fun h => hi (h ▸ hj)
        rw [update_of_ne hn, update_of_ne hn, he j hj]
  obtain ⟨T, U, hT, _, ht, hu, he⟩ := aux Finset.univ
  have h : T = U := funext fun i => he i (Finset.mem_univ i)
  exact ⟨T, hT, ht, h.symm ▸ hu⟩

theorem prime_locus (hg : ∀ i, RationalGroup (G i)) (hp : ∀ i, (vanishing (G i)).IsPrime) :
    (MvPolynomial.vanishingIdeal ℂ (locus G)).IsPrime := by
  constructor
  · intro he
    have h : (1 : MvPolynomial (Index r n) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ (locus G) := by
      rw [he]
      trivial
    have hu : graph (fun _ : Fin n => (1 : Mat r)) ∈ locus G := ⟨_, fun i => (hg i).one_mem, rfl⟩
    exact one_ne_zero ((map_one _).symm.trans (h _ hu))
  · intro p q hpq
    by_contra! hn
    simp only [MvPolynomial.mem_vanishingIdeal_iff] at hn
    push Not at hn
    obtain ⟨⟨_, ⟨A, hA, rfl⟩, ha⟩, ⟨_, ⟨B, hB, rfl⟩, hb⟩⟩ := hn
    obtain ⟨T, hT, ht, hu⟩ := common_tuple hp hA hB ha hb
    have he := hpq (graph T) ⟨T, hT, rfl⟩
    rw [map_mul] at he
    exact mul_ne_zero ht hu he

end ZilberPink.Coordinates.MatrixWords.ProductGraph
