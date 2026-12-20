import ZilberPink.Filtered
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The linear dimension obstruction for two dual differential systems

The boundary values of the forward operator land in the
range of T. Pairing a reverse section with that range
kills the image of the forward operator. Vanishing on
the whole range forces all the reverse boundary values
to vanish as well.
-/

namespace ZilberPink.Fuchsian.Physical

open Module
variable {K V W B : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]

theorem dual_index (D E : V →ₗ[K] W) (q : W →ₗ[K] B) (T : B →ₗ[K] B)
    (L : V →ₗ[K] Dual K B) (hr : ∀ x, q (D x) ∈ T.range)
    (ha : ∀ x y, L y (q (D x)) = 0) (he : ∀ y, (∀ b, L y (T b) = 0) → q (E y) = 0)
    (hd : finrank K T.range + 2*finrank K q.ker < 2*finrank K V) :
    (∃ x, x ≠ 0 ∧ D x = 0) ∨ (∃ y, y ≠ 0 ∧ E y = 0) := by
  by_contra! h
  have hi (F : V →ₗ[K] W) (hf : ∀ x, x ≠ 0 → F x ≠ 0) : Function.Injective F :=
    LinearMap.ker_eq_bot.mp (bot_unique fun x hx => by
      change x = 0
      exact Classical.byContradiction fun hn => hf x hn hx)
  let R := (q.comp D).codRestrict T.range hr
  let S := (T.range.subtype.dualMap).comp L
  have hu : S.range ≤ R.range.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨y,rfl⟩
    exact ha y x
  have hp : R.ker.map D ≤ q.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact congrArg Subtype.val (show R v = 0 from hv)
  have hk : S.ker.map E ≤ q.ker := by
    rintro _ ⟨v,hv,rfl⟩
    apply he
    intro b
    exact DFunLike.congr_fun (show S v = 0 from hv) ⟨T b,⟨b,rfl⟩⟩
  have h₁ := (Submodule.equivMapOfInjective D (hi D h.1) R.ker).finrank_eq.le.trans (Submodule.finrank_mono hp)
  have h₂ := (Submodule.equivMapOfInjective E (hi E h.2) S.ker).finrank_eq.le.trans (Submodule.finrank_mono hk)
  have h₃ := Submodule.finrank_mono hu
  have h₄ := Subspace.finrank_add_finrank_dualAnnihilator_eq R.range
  have h₅ := R.finrank_range_add_finrank_ker
  have h₆ := S.finrank_range_add_finrank_ker
  omega

end ZilberPink.Fuchsian.Physical
