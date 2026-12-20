import ZilberPink.InfinitesimalIdentity

/-!
# Polynomial data and pole orders of a variation of the equation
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

def Profile (d : Fin r → ℤ) (m : ℤ) (N : PolMat r) :=
  ∀ i j, N i j ≠ 0 → ((N i j).natDegree:ℤ) ≤ m + d i - d j

theorem exists_clears (h : Fitted P A d) :
    ∃ N, Clears P 1 N A ∧ Profile d (P.card-1) N := by
  choose N he hd using h
  refine ⟨N,fun t ht => ?_,fun i j hn => by have := hd i j hn; omega⟩
  rw [pow_one]
  exact Matrix.ext fun i j => he i j t ht

private theorem inv_poles (P : Finset ℂ) : PoleDegree P (fun t => (poles P t)⁻¹) P.card :=
  ⟨1,fun t ht => by simp only [Polynomial.eval_one,mul_inv_cancel₀ ((poles_ne_zero P t).mpr ht)],by simp⟩

theorem Profile.forcing (hm : Profile d (2*(P.card:ℤ)-1) M) (hk : Clears P 2 M B) : Forcing P d B := by
  have hi (i j : Fin r) : PoleDegree P (fun t => poles P t * B t i j) (1+d j-d i-P.card) := by
    refine ⟨M i j,fun t ht => ?_,fun hn => by have := hm i j hn; omega⟩
    change evaluate M t i j = _
    rw [hk t ht,Matrix.smul_apply,smul_eq_mul,pow_two,mul_assoc]
  constructor
  · intro p hp
    obtain ⟨g,hg,he⟩ := (inv_poles P).finite hp
    choose f hf hk using fun i j => (hi i j).finite hp
    refine ⟨fun z i j => g z * f i j z,analytic_entries (fun i j => hg.mul (hf i j)),?_⟩
    have h' := eventually_all.mpr fun i => eventually_all.mpr (hk i)
    filter_upwards [he,h',eventually_off P p] with t ht hh hz
    ext i j
    change g t * f i j t = (t-p)^2 * B t i j
    rw [← ht,← hh i j]
    field_simp [(poles_ne_zero P t).mpr hz]
  obtain ⟨g,he,hg⟩ := (inv_poles P).leading
  choose f hk hf using fun i j => (hi i j).leading
  refine ⟨fun z i j => g z * f i j z,analytic_entries (fun i j => hg.mul (hf i j)),fun i j => ?_⟩
  filter_upwards [he,hk i j,eventually_off_inv P,self_mem_nhdsWithin] with t ht hh hz hn
  calc
    _ = (poles P t⁻¹)⁻¹ * (poles P t⁻¹ * B t⁻¹ i j) := (inv_mul_cancel_left₀ ((poles_ne_zero P _).mpr hz) _).symm
    _ = _ := by
      rw [ht,hh,mul_mul_mul_comm,← zpow_add₀ (show t ≠ 0 from hn),
        show (P.card:ℤ)+(1+d j-d i-P.card)=1+d j-d i by omega]

end Infinitesimal
end
end ZilberPink.Fuchsian
