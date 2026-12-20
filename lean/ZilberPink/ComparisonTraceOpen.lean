import ZilberPink.ARPrimeTarget

/-!
# A principal open part with prime vanishing ideal

Among the nonempty principal open parts choose one with
maximal ideal of equations. Further nonempty open cuts add
no equations. Dominance persists over the chosen part.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ}

theorem exists_prime_open {H : Set (Mat r)} (hH : H.Nonempty) :
    ∃ q : Pol r, (vanishing {B ∈ H | eval B q ≠ 0}).IsPrime := by
  let cut := fun q : Pol r => {B ∈ H | eval B q ≠ 0}
  have h₁ : (cut 1).Nonempty := by
    obtain ⟨B,hB⟩ := hH
    exact ⟨B,hB,by simp⟩
  obtain ⟨_,⟨q,hn,rfl⟩,hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun I => ∃ q, (cut q).Nonempty ∧ vanishing (cut q) = I) ⟨_,1,h₁,rfl⟩
  refine ⟨q,?_⟩
  change (vanishing (cut q)).IsPrime
  constructor
  · obtain ⟨B,hB⟩ := hn
    intro he
    have hm : 1 ∈ vanishing (cut q) := by rw [he]; trivial
    simpa only [map_one,one_ne_zero] using (mem_vanishing 1).mp hm B hB
  intro p t hpt
  by_cases hp : p ∈ vanishing (cut q)
  · exact Or.inl hp
  right
  have ht : (cut (q*p)).Nonempty := by
    by_contra! hu
    refine hp ((mem_vanishing _).mpr fun A hA => ?_)
    by_contra hy
    have hh : A ∈ cut (q*p) := ⟨hA.1,by rw [map_mul]; exact mul_ne_zero hA.2 hy⟩
    rwa [hu] at hh
  have hi : cut (q*p) ⊆ cut q := by
    rintro A ⟨ha,hb⟩
    exact ⟨ha,fun he => hb (by rw [map_mul,he,zero_mul])⟩
  apply hmax ⟨_,ht,rfl⟩ (vanishing_le_iff.mpr (hi.trans (subset_affine _)))
  apply (mem_vanishing _).mpr
  intro A ha
  have he := (mem_vanishing _).mp hpt A (hi ha)
  rw [map_mul,mul_eq_zero] at he
  exact he.resolve_left (fun hy => ha.2 (by rw [map_mul,hy,mul_zero]))

theorem dominant_open {G : Set (Mat r)} {H : Set (Mat s)} {F : Mat r → Mat s}
    (hd : H ⊆ affine (F '' G)) (q : Pol s) :
    {B ∈ H | eval B q ≠ 0} ⊆ affine (F '' {A ∈ G | eval (F A) q ≠ 0}) := by
  rintro B ⟨hB,hq⟩ p hp
  have he : eval B (q*p) = 0 := by
    apply hd hB
    rintro _ ⟨A,hA,rfl⟩
    rw [map_mul,mul_eq_zero]
    by_cases h : eval (F A) q = 0
    · exact Or.inl h
    exact Or.inr (hp _ ⟨A,⟨hA,h⟩,rfl⟩)
  rw [map_mul,mul_eq_zero] at he
  exact he.resolve_left hq

theorem continuous_eval_matrix (q : Pol s) : Continuous (fun T : Mat s => eval T q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval,MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : Mat s => a))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    refine hp.mul ?_
    simp only [eval,MvPolynomial.eval_X]
    fun_prop

end ZilberPink.Coordinates.MatrixWords
