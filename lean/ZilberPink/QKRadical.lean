import ZilberPink.QJRadical
import ZilberPink.QKModule

/-!
# A uniform radical exponent

Apply the module bound in rank one to multiplication by a
radical element. The resulting exponent does not depend on
the number of generators or the degree of that element.
-/

namespace ZilberPink.Separation

noncomputable section

open Nilpotence

private lemma mem_unit_span {R : Type} [CommRing R] (F : Set R) (x : Unit → R) :
    x ∈ Submodule.span R {y : Unit → R | y () ∈ F} ↔ x () ∈ Ideal.span F := by
  let W := Submodule.span R {y : Unit → R | y () ∈ F}
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h => exact Ideal.subset_span h
    | zero => exact (Ideal.span F).zero_mem
    | add _ _ _ _ ih ih' => exact (Ideal.span F).add_mem ih ih'
    | smul c _ _ ih => exact (Ideal.span F).smul_mem c ih
  · intro hx
    have ht (a : R) (ha : a ∈ Ideal.span F) : (fun _ : Unit => a) ∈ W := by
      induction ha using Submodule.span_induction with
      | mem _ h => exact Submodule.subset_span h
      | zero => exact W.zero_mem
      | add _ _ _ _ ih ih' => exact W.add_mem ih ih'
      | smul c _ _ ih => exact W.smul_mem c ih
    exact ht _ hx

theorem pow_mem_span_of_mem_radical {n D : ℕ}
    {F : Set (MvPolynomial (Fin n) ℂ)} (hF : ∀ f ∈ F, f.totalDegree ≤ D)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ∈ (Ideal.span F).radical) :
    q ^ ((D+2)^(4^n)) ∈ Ideal.span F := by
  let G := {x : Unit → Poly n | x () ∈ F}
  let W := Submodule.span (Poly n) G
  let T : Module.End (Poly n) (Unit → Poly n) := q • 1
  have he (m : ℕ) (x : Unit → Poly n) : (T^m) x = q^m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]
      rfl
  have hs : ∀ x ∈ W, T x ∈ W := fun _ hx => W.smul_mem q hx
  have hn : ∃ m : ℕ, ∀ x, (T^m) x ∈ W := by
    obtain ⟨m, hm⟩ := hq
    refine ⟨m, fun x => ?_⟩
    rw [he]
    exact (mem_unit_span F _).mpr ((Ideal.span F).mul_mem_right (x ()) hm)
  have hG (x : Unit → Poly n) (hx : x ∈ G) (i : Unit) : (x i).totalDegree ≤ D :=
    hF (x ()) hx
  have hh := moduleBound n D G hG T hs hn (fun _ => 1)
  rw [he] at hh
  simpa [Nat.add_assoc] using (mem_unit_span F _).mp hh

theorem radicalBound (n : ℕ) : RadicalBound n := by
  refine ⟨2^(4^n), 4^n, ?_⟩
  intro D F hF q hq
  have hh := pow_mem_span_of_mem_radical hF hq
  have he : (D+2)^(4^n) ≤ 2^(4^n) * (D + F.card + 1)^(4^n) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  rw [← Nat.add_sub_of_le he, pow_add]
  exact (Ideal.span _).mul_mem_right _ hh

end

end ZilberPink.Separation
