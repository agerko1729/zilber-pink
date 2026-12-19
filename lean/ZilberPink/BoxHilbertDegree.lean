import ZilberPink.BoxHilbertDivisors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import ZilberPink.CycloScaled

/-!
# Monic equations with degree bounded by a field extension

One denominator and one irreducible monic equation suffice for each
test element of the coordinate ring. No bound on the coefficients or
on the denominator is required.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

variable {A R : Type} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
variable (ρ : A →+* R) (D : ℕ) (x : R)

structure Equation where
  d : A
  nonzero : d ≠ 0
  f : Polynomial A
  monic : f.Monic
  irr : Irreducible f
  degree : f.natDegree ≤ D
  zero : f.eval₂ ρ (ρ d * x) = 0

theorem equation_of_monic {p : Polynomial A} (hm : p.Monic) (hd : p.natDegree ≤ D)
    {d : A} (hn : d ≠ 0) (he : p.eval₂ ρ (ρ d * x) = 0) : Nonempty (Equation ρ D x) := by
  classical
  let t := ρ d * x
  have h : ∃ j, ∃ q : Polynomial A, q.Monic ∧ q.eval₂ ρ t = 0 ∧ q.natDegree = j :=
    ⟨_,p,hm,he,rfl⟩
  obtain ⟨q,hq,hq',hdeg⟩ := Nat.find_spec h
  have hi : Irreducible q := by
    refine hq.irreducible_iff_natDegree.mpr ⟨fun hh => by simp [hh] at hq',fun a b ha hb hh => ?_⟩
    rw [← hh,eval₂_mul,mul_eq_zero] at hq'
    rw [← hh,natDegree_mul ha.ne_zero hb.ne_zero] at hdeg
    rcases hq' with h₁|h₂
    · have := Nat.find_min' h ⟨a,ha,h₁,rfl⟩
      right
      omega
    have := Nat.find_min' h ⟨b,hb,h₂,rfl⟩
    left
    omega
  exact ⟨⟨d,hn,q,hq,hi,hdeg.le.trans ((Nat.find_min' h ⟨p,hm,he,rfl⟩).trans hd),hq'⟩⟩

variable {B K L : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Field K] [Algebra B K] [IsFractionRing B K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem equation_of_finite (ι : R →+* L) (hi : Function.Injective ι) (σ : B →+* A)
    (he : ∀ a, ι (ρ (σ a)) = algebraMap K L (algebraMap B K a)) :
    Nonempty (Equation ρ (Module.finrank K L) x) := by
  letI : Algebra B L := ((algebraMap K L).comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hv : IsAlgebraic B (ι x) := (IsFractionRing.isAlgebraic_iff B K L).mpr (IsIntegral.of_finite K _).isAlgebraic
  obtain ⟨d,hd,hz⟩ := hv.exists_integral_multiple
  let p := minpoly B (d • ι x)
  have hp : p.Monic := minpoly.monic hz
  have hf : p.natDegree ≤ Module.finrank K L := by
    rw [← hp.natDegree_map (algebraMap B K),← minpoly.isIntegrallyClosed_eq_field_fractions' K hz]
    exact minpoly.natDegree_le _
  have hb : Function.Injective (algebraMap B L) := (algebraMap K L).injective.comp (IsFractionRing.injective B K)
  have hs : Function.Injective σ := fun _ _ hh => hb ((he _).symm.trans ((congrArg (ι ∘ ρ) hh).trans (he _)))
  apply equation_of_monic ρ _ x (hp.map σ) ((hp.natDegree_map σ).trans_le hf) (fun h => hd (hs (h.trans (map_zero _).symm)))
  apply hi
  rw [hom_eval₂,map_zero,eval₂_map,map_mul,
    show (ι.comp ρ).comp σ = algebraMap B L from RingHom.ext he,
    show ι (ρ (σ d)) = algebraMap B L d from he d,← Algebra.smul_def]
  exact minpoly.aeval B _

end
end ZilberPink.BoxHilbert
