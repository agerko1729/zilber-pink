import ZilberPink.InfinitesimalDegrees

/-!
# Reading normalized residues directly from a polynomial numerator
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

variable {q : Polynomial ℂ} {m : ℤ} {f g : ℂ → ℂ}

def residue (P : Finset ℂ) (N : PolMat r) (t : ℂ) := (poles (P.erase t) t)⁻¹ • evaluate N t

theorem normalAt_iff (h : Clears P 1 N A) (hp : p ∈ P) :
    NormalAt A p ↔ UnitSpectrum (residue P N p) := by
  let G := fun t => (poles (P.erase p) t)⁻¹ • evaluate N t
  have ha : AnalyticAt ℂ G p := ((analyticAt_poles _ p).inv ((poles_ne_zero _ p).mpr (Finset.notMem_erase _ _))).fun_smul
    (frobenius_analytic (analytic_evaluate N p))
  have he : ∀ᶠ t in 𝓝[≠] p, (t-p) • A t = G t := by
    filter_upwards [eventually_off P p] with t ht
    have hk : poles (P.erase p) t ≠ 0 := (poles_ne_zero _ _).mpr fun hu => ht (Finset.mem_of_mem_erase hu)
    rw [show G t = (poles (P.erase p) t)⁻¹ • evaluate N t from rfl,h t ht,pow_one,smul_smul,
      ← show poles (P.erase p) t * (t-p) = poles P t from Finset.prod_erase_mul _ _ hp,inv_mul_cancel_left₀ hk]
  constructor
  · rintro ⟨H,hH,hs,hk⟩
    have hu : H =ᶠ[𝓝[≠] p] G := (hk.and he).mono fun _ ht => ht.1.symm.trans ht.2
    change UnitSpectrum (G p)
    rw [← ((hH.frequently_eq_iff_eventually_eq ha).mp hu.frequently).self_of_nhds]
    exact hs
  exact fun hs => ⟨G,ha,hs,he⟩

def topValue (n : ℤ) (q : Polynomial ℂ) : ℂ := if 0 ≤ n then q.coeff n.toNat else 0

theorem leading_value (he : ∀ t ∉ P, q.eval t = poles P t * f t)
    (hd : q ≠ 0 → (q.natDegree:ℤ) ≤ (P.card:ℤ) - m)
    (hg : AnalyticAt ℂ g 0) (hl : Leading f m g) :
    g 0 = topValue (P.card-m) q := by
  let n := (P.card:ℤ) - m
  let K := fun t : ℂ => ∏ p ∈ P, (1-t*p)
  have hK : AnalyticAt ℂ K 0 := P.analyticAt_fun_prod fun _ _ =>
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hv : ∀ᶠ t in 𝓝[≠] (0:ℂ), K t * g t = t^n * q.eval t⁻¹ := by
    filter_upwards [hl,off_inv P,self_mem_nhdsWithin] with t ht ho hn
    have hK' : K t = t^P.card * poles P t⁻¹ := by
      unfold K poles
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by rw [mul_sub,mul_inv_cancel₀ (show t ≠ 0 from hn)]
    rw [he _ ho,ht,hK',← zpow_natCast t P.card,show (P.card:ℤ)=n+m by omega,zpow_add₀ hn]
    ring
  by_cases hq : q = 0
  · have hz : ∀ᶠ t in 𝓝[≠] (0:ℂ), (K*g) t = 0 := by simpa only [hq,Polynomial.eval_zero,mul_zero,Pi.mul_apply] using hv
    have hh := ((hK.mul hg).frequently_zero_iff_eventually_zero.mp hz.frequently).self_of_nhds
    simpa [K,hq,topValue] using hh
  have hq' := hd hq
  let k := (n - q.natDegree).toNat
  have ha : AnalyticAt ℂ q.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  have hf : ∀ᶠ t in 𝓝 (0:ℂ), K t * g t = t^k * q.reverse.eval t := by
    apply ((hK.mul hg).frequently_eq_iff_eventually_eq ((analyticAt_id.pow k).mul ha)).mp
    apply Eventually.frequently
    filter_upwards [hv,self_mem_nhdsWithin] with t ht hn
    change K t * g t = t^k * q.reverse.eval t
    rw [ht,eval_reverse _ hn,← mul_assoc,← pow_add,← zpow_natCast,show ((k+q.natDegree:ℕ):ℤ)=n by omega]
  have hh := hf.self_of_nhds
  rw [show K 0 = 1 by simp [K],one_mul,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse] at hh
  rw [hh,topValue,if_pos (by omega)]
  by_cases hn : k = 0
  · rw [hn,pow_zero,one_mul,show ((P.card:ℤ)-m).toNat=q.natDegree by omega]
    rfl
  rw [zero_pow hn,zero_mul,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end Infinitesimal
end
end ZilberPink.Fuchsian
