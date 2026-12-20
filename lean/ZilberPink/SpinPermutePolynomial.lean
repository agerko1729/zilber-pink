import ZilberPink.TupleSpecialization
import ZilberPink.Base

/-! In an algebraic family a root at zero stays isolated over all specializations of the center. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

variable {d : ℕ}

open Specialization
local notation "K" => algebraicClosure ℚ ℂ
local notation "R" => MvPolynomial (Fin d) K

private theorem continuous_family (p : Polynomial R) :
    Continuous (fun u : Vec d × ℂ => p.eval₂ (value u.1) u.2) := by
  obtain ⟨g,rfl⟩ := (MvPolynomial.finSuccEquiv K d).surjective p
  simp_rw [←value_cons _ _ g]
  exact (continuous_value _).comp (continuous_pi fun i => Fin.cases continuous_snd
    (fun j => (continuous_apply j).comp continuous_fst) i)

theorem isolated_on_specializations (x : Vec d) (p : Polynomial R) (h : p.eval₂ (value x) 1 ≠ 0) :
    ∀ᶠ u : Vec d × ℂ in 𝓝 (x,0), Specialization.Specializes x u.1 → p.eval₂ (value u.1) u.2 = 0 → u.2 = 0 := by
  induction p using Polynomial.recOnHorner with
  | M0 => simp at h
  | MC p a h₀ _ ih =>
    by_cases ha : value x a = 0
    · have hp : p.eval₂ (value x) 1 ≠ 0 := by simpa only [Polynomial.eval₂_add,Polynomial.eval₂_C,ha,add_zero] using h
      filter_upwards [ih hp] with u hu hs he
      have hv : value u.1 a = 0 := hs a ha
      rw [Polynomial.eval₂_add,Polynomial.eval₂_C,hv,add_zero] at he
      exact hu hs he
    have he : (p + Polynomial.C a).eval₂ (value x) 0 ≠ 0 := by
      simpa [Polynomial.eval₂_at_zero,h₀] using ha
    filter_upwards [(continuous_family (p + Polynomial.C a)).continuousAt.eventually_ne he] with u hu _ hv
    exact (hu hv).elim
  | MX p _ ih =>
    have hp : p.eval₂ (value x) 1 ≠ 0 := by simpa only [Polynomial.eval₂_mul,Polynomial.eval₂_X,mul_one] using h
    filter_upwards [ih hp] with u hu hs he
    rw [Polynomial.eval₂_mul,Polynomial.eval₂_X] at he
    exact (mul_eq_zero.mp he).elim (hu hs) id

theorem exists_vertical_polynomial (p : R) {a : Vec d} (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    ∃ q : Polynomial R, ∀ y z, q.eval₂ (value y) z = value (y + z • a) p := by
  induction p using MvPolynomial.induction_on with
  | C b => exact ⟨Polynomial.C (MvPolynomial.C b),by simp [value]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun y z => by rw [Polynomial.eval₂_add,hP,hQ,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    let b : K := ⟨a i,mem_algebraicClosure_iff.mpr (ha i)⟩
    let Q : Polynomial R := Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.C b)
    refine ⟨P*Q,fun y z => ?_⟩
    rw [Polynomial.eval₂_mul,hP,map_mul]
    congr 1
    simp [Q,value,b]
    exact mul_comm _ _

end
end ZilberPink.Coordinates.ScalarIncidence
