import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# An eventual relation over a field

For a stable space of relations any vector sent into
that space by some iterate is sent there by the
iterate of order equal to the ambient dimension.
-/

namespace ZilberPink.Separation.Nilpotence

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem mem_at_finrank (S : Submodule K V) (T : Module.End K V) (hs : S ≤ S.comap T)
    {x : V} {N : ℕ} (hn : (T ^ N) x ∈ S) : (T ^ finrank K V) x ∈ S := by
  let U : Module.End K (V ⧸ S) := S.mapQ S T hs
  have he (i : ℕ) : (U ^ i) (S.mkQ x) = S.mkQ ((T ^ i) x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have hh : S.mkQ x ∈ LinearMap.ker (U ^ N) := by
    rw [LinearMap.mem_ker, he]
    exact (Submodule.Quotient.mk_eq_zero S).mpr hn
  have hk := Module.End.ker_pow_le_ker_pow_finrank U N hh
  rw [← Module.End.ker_pow_eq_ker_pow_finrank_of_le S.finrank_quotient_le, LinearMap.mem_ker, he] at hk
  exact (Submodule.Quotient.mk_eq_zero S).mp hk

end ZilberPink.Separation.Nilpotence
