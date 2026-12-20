import ZilberPink.InfinitesimalColumns

/-!
# The linearized comparison operator preserves the prescribed degree profiles
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

variable {m n : ℤ}

theorem profile_iff : Profile d m Q ↔ ∀ i j (k : ℕ), m+d i-d j < (k:ℤ) → (Q i j).coeff k = 0 := by
  constructor
  · intro h i j k hk
    by_cases he : Q i j = 0
    · rw [he,Polynomial.coeff_zero]
    have := h i j he
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  intro h i j hn
  by_contra! hh
  exact Polynomial.leadingCoeff_ne_zero.mpr hn (h i j _ hh)

theorem Profile.sub (h : Profile d m Q) (k : Profile d m R) : Profile d m (Q-R) := by
  apply profile_iff.mpr
  intro i j l hl
  rw [Matrix.sub_apply,Polynomial.coeff_sub,profile_iff.mp h i j l hl,profile_iff.mp k i j l hl,sub_zero]

theorem Profile.deriv (h : Profile d m Q) : Profile d (m-1) (derivative Q) := by
  apply profile_iff.mpr
  intro i j l hl
  rw [derivative,Polynomial.coeff_derivative,profile_iff.mp h i j (l+1) (by omega),zero_mul]

private theorem product_coeff {q v : Polynomial ℂ} {k : ℕ}
    (h : q ≠ 0 → (q.natDegree:ℤ) ≤ m) (g : v ≠ 0 → (v.natDegree:ℤ) ≤ n)
    (hk : m+n < (k:ℤ)) : (q*v).coeff k = 0 := by
  by_cases hq : q = 0
  · rw [hq,zero_mul,Polynomial.coeff_zero]
  by_cases hv : v = 0
  · rw [hv,mul_zero,Polynomial.coeff_zero]
  have h₁ := h hq
  have h₂ := g hv
  have h₃ : (q*v).natDegree ≤ q.natDegree+v.natDegree := Polynomial.natDegree_mul_le
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem Profile.mul (h : Profile d m Q) (k : Profile d n R) : Profile d (m+n) (Q*R) := by
  apply profile_iff.mpr
  intro i j l hl
  rw [Matrix.mul_apply,Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun a _ => product_coeff (h i a) (k a j) (by omega)

theorem Profile.smul {q : Polynomial ℂ} (h : Profile d m Q) (hq : q ≠ 0 → (q.natDegree:ℤ) ≤ n) :
    Profile d (n+m) (q • Q) := by
  apply profile_iff.mpr
  intro i j l hl
  exact product_coeff hq (h i j) (by omega)

theorem profile_operator (hn : Profile d ((P.card:ℤ)-1) N) (hq : Profile d P.card Q) :
    Profile d (2*(P.card:ℤ)-1) (operator P N Q) := by
  let p := polePolynomial P
  have hp : p.natDegree ≤ P.card := denominator_degree _
  have h₁ := hq.deriv.smul (q := p) (n := (P.card:ℤ)) (fun _ => by omega)
  have hd : p.derivative ≠ 0 → (p.derivative.natDegree:ℤ) ≤ (P.card:ℤ)-1 := by
    intro he
    have hk := Polynomial.natDegree_derivative_le p
    have hv : p.natDegree ≠ 0 := by
      intro hu
      apply he
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu,Polynomial.derivative_C]
    omega
  have h₂ := hq.smul hd
  have h₃ := hn.mul hq
  have h₄ := hq.mul hn
  rw [show (P.card:ℤ)+(P.card-1)=2*P.card-1 by ring] at h₁ h₄
  rw [show (P.card:ℤ)-1+P.card=2*P.card-1 by ring] at h₂ h₃
  exact (h₁.sub h₂).sub (h₃.sub h₄)

end Infinitesimal
end
end ZilberPink.Fuchsian
