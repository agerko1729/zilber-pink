import ZilberPink.BBTExistCoordinate
import ZilberPink.BBTExistPolynomial

/-!
# Powers of a point ideal and analytic growth
-/

namespace ZilberPink.PrimeChart

open Coordinates Asymptotics Filter IsLocalRing
open scoped Topology
noncomputable section

variable {n d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P}
    {s : Vec d → Vec n} (hs : AnalyticAt ℂ s 0) (h₀ : s 0 = x)
    (hl : ∀ᶠ t in 𝓝 0, s t ∈ locus P)

include hs h₀ hl

private theorem growth_ideal (k : ℕ) {a : Coord P} (ha : a ∈ pointIdeal P hx ^ k) :
    (fun t => readCoord P a (s t)) =O[𝓝 0] fun t => ‖t‖^k := by
  have hf (b : Coord P) : AnalyticAt ℂ (fun t => readCoord P b (s t)) 0 :=
    (analytic_readCoord P b _).comp hs
  have hb {b : Coord P} (hb : b ∈ pointIdeal P hx) :
      (fun t => readCoord P b (s t)) =O[𝓝 0] fun t => ‖t‖ := by
    have hz : readCoord P b (s 0) = 0 := by rw [h₀,readCoord_eq P hx]; exact hb
    simpa only [hz,sub_zero] using (hf b).differentiableAt.isBigO_sub.norm_right
  induction k generalizing a with
  | zero => simpa only [pow_zero] using (hf a).continuousAt.tendsto.isBigO_one ℝ
  | succ k ih =>
    rw [pow_succ (pointIdeal P hx)] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb'
      apply ((ih ha).mul (hb hb')).congr' _ (Eventually.of_forall fun _ => (pow_succ _ _).symm)
      filter_upwards [hl] with t ht
      simp only [readCoord_eq P ht,map_mul]
    · intro a b ha hb'
      apply (ha.add hb').congr' _ .rfl
      filter_upwards [hl] with t ht
      simp only [readCoord_eq P ht,map_add]

theorem growth_local (k : ℕ) {a : Coord P}
    (ha : algebraMap (Coord P) (Local P hx) a ∈ maximalIdeal (Local P hx) ^ k) :
    (fun t => readCoord P a (s t)) =O[𝓝 0] fun t => ‖t‖^k := by
  let I := pointIdeal P hx
  let R := Local P hx
  have hm : I.map (algebraMap (Coord P) R) = maximalIdeal R := Localization.AtPrime.map_eq_maximalIdeal
  rw [← hm,← Ideal.map_pow] at ha
  obtain ⟨b,hb,hba⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl R (I^k) a).mp ha
  have hf : ContinuousAt (fun t => readCoord P b (s t)) 0 := ((analytic_readCoord P b _).comp hs).continuousAt
  have hn : readCoord P b (s 0) ≠ 0 := by rw [h₀,readCoord_eq P hx]; exact hb
  have h := ((hf.inv₀ hn).tendsto.isBigO_one ℝ).mul (growth_ideal hs h₀ hl k hba)
  apply h.congr' _ (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [hl,hf.eventually_ne hn] with t ht hne
  change (readCoord P b (s t))⁻¹ * readCoord P (b * a) (s t) = _
  rw [readCoord_eq P ht (b*a),map_mul,← readCoord_eq P ht b,← readCoord_eq P ht a,
    inv_mul_cancel_left₀ hne]

end
end ZilberPink.PrimeChart
