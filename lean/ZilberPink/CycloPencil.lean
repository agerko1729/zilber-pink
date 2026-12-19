import ZilberPink.CycloSpecialization
import ZilberPink.CycloPushDegree

/-!
# Irreducibility of a rational pencil at large prime conductors
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {Q R : Polynomial E}

theorem join_finite [NumberField E] {p : ℕ} {ζ : ℂ} (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p) :
    NumberField (join E ζ) := by
  letI := numberField hp hζ
  letI : FiniteDimensional ℚ (join E ζ) := IntermediateField.finiteDimensional_sup E (field ζ)
  exact NumberField.of_module_finite ℚ _

theorem equation_regular (hc : IsCoprime Q R) {t x : ℂ} (hx : (equation Q R t).eval x = 0) :
    R.eval₂ (algebraMap E ℂ) x ≠ 0 := by
  intro h
  have he := (equation_root Q R x t).mp hx
  rw [h,zero_mul] at he
  obtain ⟨u,v,hu⟩ := hc
  have hh := congrArg (fun f : Polynomial E => f.eval₂ (algebraMap E ℂ) x) hu
  simp [eval₂_add,eval₂_mul,he.symm,h] at hh

variable (hq : Q.Monic) (hd : R.natDegree < Q.natDegree) (hr : R ≠ 0) (hcop : IsCoprime Q R) (hs : Q.Separable)
include hq hd hr hcop hs

theorem pencil_correspondence : Correspondence (X-C X) (pencil Q R) Q R := by
  have H (x y : ℂ) : (atValue (E:=E) (X-C X) x).eval y = y-x := by simp [atValue]
  have hm := pencil_degree hq hd
  refine ⟨monic_X_sub_C _,by simp,(prime_X_sub_C _).irreducible,hr,hm.monic,?_,?_,?_,?_⟩
  · rw [hm.natDegree_eq]; omega
  · rw [at_pencil]
    simpa [equation] using (hs.map (f:=algebraMap E ℂ))
  · intro x y t he hy
    rw [H,sub_eq_zero] at hy
    rw [hy,at_pencil,equation_root]
    exact he
  intro y hy
  rw [at_pencil] at hy
  refine ⟨y,equation_regular hcop hy,?_,by rw [H,sub_self]⟩
  rw [← (equation_root _ _ _ _).mp hy,mul_zero]

theorem irreducible_pencil [NumberField E] :
    ∃ B : ℕ, ∀ p > B, Nat.Prime p → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      Irreducible (specialize (pencil Q R) ζ) := by
  have h := pencil_correspondence hq hd hr hcop hs
  exact irreducible_specialization h.target h.degree (fun _ hk => h.power hk)

omit hq hd hr hcop hs

theorem irreducible_at_prime [NumberField E] {F : Polynomial (Polynomial E)}
    (hm : F.Monic) (hd : 0 < F.natDegree) (hi : Irreducible F) (hs : (atValue F 0).Separable) :
    ∃ B : ℕ, ∀ p > B, Nat.Prime p → ∀ ζ : ℂ, IsPrimitiveRoot ζ p → Irreducible (specialize F ζ) :=
  irreducible_specialization hm hd (power_of_separable hm hd hi hs)

end
end ZilberPink.CycloSpecialization
