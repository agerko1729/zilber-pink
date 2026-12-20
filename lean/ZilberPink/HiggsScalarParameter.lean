import ZilberPink.HiggsScalarLocal
import ZilberPink.PlaneVariationGauge
import ZilberPink.HiggsGermMarking

/-!
# Algebraic coordinates at the punctures after ramification
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation HodgeMinors
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

local notation "l" => 𝓝[≠] (0:ℂ)
variable {r : ℕ} {P : Finset ℂ} {m : ℕ} {t : ℂ} (q : Pole P)

theorem power_tends (hm : 0 < m) : Tendsto (fun t : ℂ => t^m) l l := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : ContinuousAt (fun t : ℂ => t^m) 0 := by fun_prop
    simpa only [zero_pow hm.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact pow_ne_zero _ ht

theorem scale_tends {c : ℂ} (hc : c ≠ 0) : Tendsto (fun t : ℂ => c*t) l l := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : ContinuousAt (fun t : ℂ => c*t) 0 := by fun_prop
    simpa only [mul_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_ne_zero hc ht

theorem mero_power {F : ℂ → Mat r} (hf : MeromorphicAt F 0) (hm : 0 < m) :
    MeromorphicAt (fun t : ℂ => F (t^m)) 0 := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨m*n,?_⟩
  simpa only [sub_zero,pow_mul,Function.comp_def,id_eq] using
    hn.comp_of_eq (analyticAt_id.pow m) (zero_pow hm.ne')

def param (q : Pole P) (m : ℕ) (t : ℂ) := q.back (t^m)

theorem param_rational (m : ℕ) : Rational (param q m) := by
  cases q
  · exact (Rational.identity.pow m).inv ((show ∀ᶠ t in l, t ≠ 0 from self_mem_nhdsWithin).mono fun _ h => pow_ne_zero _ h)
  exact (Rational.const _).add (Rational.identity.pow _)

theorem param_near (hm : 0 < m) : ∀ᶠ t in l, param q m t ∈ q.region ∧ param q m t ∉ P :=
  (power_tends hm).eventually q.near_back

theorem param_deriv (ht : t ≠ 0) (m : ℕ) : HasDerivAt (param q m)
    (if q = none then -(m*t^(m-1)) / (t^m)^2 else m*t^(m-1)) t := by
  have h : HasDerivAt (fun t : ℂ => t^m) (m*t^(m-1)) t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).fun_pow m
  cases q
  · rw [if_pos rfl]
    exact h.fun_inv (pow_ne_zero _ ht)
  rw [if_neg (by simp)]
  exact h.const_add _

theorem param_algebraic (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ht : IsAlgebraic ℚ t) (hn : t ≠ 0) (m : ℕ) :
    IsAlgebraic ℚ (param q m t) ∧ IsAlgebraic ℚ (deriv (param q m) t) := by
  let K := algebraicClosure ℚ ℂ
  have ht' : t ∈ K := mem_algebraicClosure_iff.mpr ht
  have hm : (m:ℂ) * t^(m-1) ∈ K := K.mul_mem (K.natCast_mem m) (pow_mem ht' _)
  have hk := pow_mem ht' m
  rw [(param_deriv q hn m).deriv,← mem_algebraicClosure_iff,← mem_algebraicClosure_iff]
  cases q with
  | none => rw [if_pos rfl]; exact ⟨K.inv_mem hk,K.div_mem (K.neg_mem hm) (pow_mem hk _)⟩
  | some p => rw [if_neg (by simp)]; exact ⟨K.add_mem (mem_algebraicClosure_iff.mpr (hp _ p.property)) hk,hm⟩

theorem param_rate (hm : 0 < m) (ht : t ≠ 0) :
    deriv (param q m) t * q.rate (param q m t) = t⁻¹ * (m:ℂ) * turn⁻¹ := by
  have h : t^m = t^(m-1) * t := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [(param_deriv q ht m).deriv]
  cases q with
  | none =>
    rw [if_pos rfl,show param (none : Pole P) m t = (t^m)⁻¹ from rfl,
      Pole.rate_infinity P (inv_ne_zero (pow_ne_zero _ ht)),inv_inv,h]
    field_simp
  | some p =>
    have hn : p.val + t^m ≠ p.val := by simpa using pow_ne_zero m ht
    rw [if_neg (by simp),show param (some p) m t = p.val + t^m from rfl,Pole.rate_finite p hn,add_sub_cancel_left,h]
    field_simp

end
end ZilberPink.ArithmeticDerivation
