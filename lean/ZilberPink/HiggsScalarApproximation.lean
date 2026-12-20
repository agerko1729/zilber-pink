import ZilberPink.HiggsScalarLocal
import ZilberPink.GaugeLineSteps

/-!
# Rational approximation of an upper meromorphic comparison

Truncating the principal part and sufficiently many
Taylor coefficients preserves its lattice at the origin.
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation FilteredLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

private theorem approximation {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (n : ℕ) :
    ∃ u g : ℂ → ℂ, Rational u ∧ AnalyticAt ℂ g 0 ∧ ∀ᶠ t in l, f t = u t + t^n * g t := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => 0,f,Rational.const _,h,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := h
    obtain ⟨u,g,hu,hg,hk⟩ := ih ⟨_,hb.has_fpower_series_dslope_fslope⟩
    refine ⟨fun t => f 0 + t * u t,g,(Rational.const _).add (Rational.identity.mul hu),hg,?_⟩
    filter_upwards [hk] with t ht
    have he := sub_smul_dslope f 0 t
    rw [sub_zero,smul_eq_mul,ht] at he
    rw [pow_succ]
    linear_combination -he

variable {r : ℕ} {a : Fin r → ℤ} {F : ℂ → Mat r}

private theorem approximate_matrix (h : MeromorphicAt F 0) (ha : ∀ᶠ t in l, upper a (F t)) (n : ℕ) :
    ∃ U G : ℂ → Mat r, RationalMatrix U ∧ (∀ t, upper a (U t)) ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ t in l, F t = U t + t^n • G t := by
  obtain ⟨k,hk⟩ := h
  have hs (i j) : ∃ u g : ℂ → ℂ, Rational u ∧ (∀ t, a i < a j → u t = 0) ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ t in l, F t i j = u t + t^n * g t := by
    by_cases hij : a i < a j
    · exact ⟨fun _ => 0,fun _ => 0,Rational.const _,fun _ _ => rfl,analyticAt_const,
        ha.mono fun t ht => by simp only [ht i j hij,mul_zero,add_zero]⟩
    obtain ⟨u,g,hu,hg,he⟩ := approximation (LogDegree.analytic_entry hk i j) (n+k)
    have hx : ∀ᶠ t in l, t^k ≠ 0 := (show ∀ᶠ t in l, t ≠ 0 from self_mem_nhdsWithin).mono fun _ ht => pow_ne_zero _ ht
    refine ⟨fun t => u t / t^k,g,hu.div (Rational.identity.pow k) hx,fun _ hh => (hij hh).elim,hg,?_⟩
    filter_upwards [he,hx] with t ht hn
    change (t-0)^k * F t i j = _ at ht
    rw [sub_zero,pow_add] at ht
    apply mul_left_cancel₀ hn
    rw [ht,mul_add,mul_div_cancel₀ _ hn]
    ring
  choose u g hu hv hg he using hs
  refine ⟨fun t i j => u i j t,fun t i j => g i j t,hu,fun t i j => hv i j t,analytic_entries hg,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht
  exact Matrix.ext ht

theorem approximate_upper (h : MeromorphicAt F 0) (hi : MeromorphicAt (fun t => (F t)⁻¹) 0)
    (ha : ∀ᶠ t in l, upper a (F t)) (hd : ∀ᶠ t in l, (F t).det ≠ 0) :
    ∃ U K : ℂ → Mat r, RationalMatrix U ∧ (∀ t, upper a (U t)) ∧ AnalyticAt ℂ K 0 ∧ K 0 = 1 ∧
      ∀ᶠ t in l, U t = K t * F t := by
  obtain ⟨k,hk⟩ := hi
  obtain ⟨U,G,hU,hv,hG,he⟩ := approximate_matrix h ha (k+1)
  let K := fun t => 1 - t • (G t * ((t-0)^k • (F t)⁻¹))
  have hK : AnalyticAt ℂ K 0 := analyticAt_const.sub (analyticAt_id.fun_smul (hG.fun_mul hk))
  refine ⟨U,K,hU,hv,hK,by simp [K],?_⟩
  filter_upwards [he,hd] with t ht hd
  unfold K
  rw [sub_mul,one_mul,smul_mul_assoc,mul_assoc,smul_mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    mul_smul_comm,mul_one,sub_zero,smul_smul,← pow_succ',ht,add_sub_cancel_right]

end
end ZilberPink.ArithmeticDerivation
