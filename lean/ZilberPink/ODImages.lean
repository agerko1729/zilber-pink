import ZilberPink.ODAmalgam
import ZilberPink.ODSpecialize
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Meeting two polynomial images

When two polynomial parametrizations satisfy the same
equations their images meet, even after restricting each
source to a nonempty principal open set.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial Set

variable {I J T K : Type} [Field K] [IsAlgClosed K] [Finite I] [Finite J]

noncomputable def values (P : T → MvPolynomial I K) (a : I → K) : T → K := fun t => eval a (P t)

omit [IsAlgClosed K] [Finite I] in
theorem eval_values (P : T → MvPolynomial I K) (a : I → K) (q : MvPolynomial T K) :
    eval a (eval₂Hom C P q) = eval (values P a) q := by
  have h : (eval a).comp (eval₂Hom C P) = eval (values P a) := by ext <;> simp [values]
  exact DFunLike.congr_fun h q

theorem same_equations_meet (P : T → MvPolynomial I K) (Q : T → MvPolynomial J K)
    (h : ∀ q : MvPolynomial T K,
      (∀ a, eval (values P a) q = 0) ↔ (∀ b, eval (values Q b) q = 0))
    {d : MvPolynomial I K} {e : MvPolynomial J K} (hd : d ≠ 0) (he : e ≠ 0) :
    ∃ (a : I → K) (b : J → K), eval a d ≠ 0 ∧ eval b e ≠ 0 ∧ values P a = values Q b := by
  let f := algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K))
  let g := algebraMap (MvPolynomial J K) (FractionRing (MvPolynomial J K))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hg : Function.Injective g := IsFractionRing.injective _ _
  let u := f.comp (eval₂Hom C P)
  let v := g.comp (eval₂Hom C Q)
  have H {A : Type} [Finite A] (R : T → MvPolynomial A K) (q : MvPolynomial T K) :
      eval₂Hom C R q = 0 ↔ ∀ a, eval (values R a) q = 0 := by
    constructor
    · intro hr a
      rw [← eval_values, hr, map_zero]
    exact fun hr => MvPolynomial.funext fun a => by rw [eval_values, hr, map_zero]
  have hker : RingHom.ker u = RingHom.ker v := by
    ext q
    change f (eval₂Hom C P q) = 0 ↔ g (eval₂Hom C Q q) = 0
    rw [← f.map_zero, ← g.map_zero, hf.eq_iff, hg.eq_iff, H, H, h]
  obtain ⟨F, _, i, j, hij⟩ := exists_common_field u v hker
  have hq (q : MvPolynomial T K) : i (f (eval₂Hom C P q)) = j (g (eval₂Hom C Q q)) :=
    DFunLike.congr_fun hij q
  have hc : (i.comp f).comp C = (j.comp g).comp C := by
    ext a
    simpa using hq (C a)
  obtain ⟨a, b, ha, hb, hab⟩ := specialize_pair (i.comp f) (j.comp g) hc d e
    (fun hx => hd ((i.injective.comp hf) (hx.trans (i.comp f).map_zero.symm)))
    (fun hx => he ((j.injective.comp hg) (hx.trans (j.comp g).map_zero.symm)))
  exact ⟨a, b, ha, hb, funext fun t => hab (P t) (Q t) (by simpa using hq (X t))⟩

end ZilberPink.OrbitDescent
