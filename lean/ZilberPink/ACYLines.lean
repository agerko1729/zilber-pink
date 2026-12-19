import ZilberPink.ACYDirections
import ZilberPink.ACXEnds

/-!
# Rational functions on lines and polynomial denominators
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates PrimeChart
open scoped Topology

variable {d : ℕ} {a v : Vec d} {p : Pol d}

noncomputable def along (p : Pol d) (a v : Vec d) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) p

theorem eval_along (p : Pol d) (a v : Vec d) (z : ℂ) :
    (along p a v).eval z = MvPolynomial.eval (line a v z) p := by
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ _ _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id _ := by ext; simp
  have hg : (Polynomial.evalRingHom z) ∘ (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) =
      line a v z := by ext i; simp [line]; exact mul_comm _ _
  rw [hc,hg]
  rfl

theorem along_ne_zero (hp : MvPolynomial.eval a p ≠ 0) (v : Vec d) : along p a v ≠ 0 := by
  intro h
  have he := eval_along p a v 0
  rw [h,Polynomial.eval_zero,line_zero] at he
  exact hp he.symm

noncomputable def punctures (p : Pol d) (a v : Vec d) : Finset ℂ := (along p a v).roots.toFinset

theorem off_punctures (hp : MvPolynomial.eval a p ≠ 0) (v : Vec d) (z : ℂ) :
    z ∉ punctures p a v ↔ MvPolynomial.eval (line a v z) p ≠ 0 := by
  rw [punctures,Multiset.mem_toFinset,Polynomial.mem_roots (along_ne_zero hp v),Polynomial.IsRoot,eval_along]

private theorem factor_poles (p : Polynomial ℂ) :
    ∃ q : Polynomial ℂ, ∀ z, p.eval z = poles p.roots.toFinset z * q.eval z := by
  have hh : (∏ a ∈ p.roots.toFinset, (Polynomial.X - Polynomial.C a)) ∣ p :=
    (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.dedup_le _))).trans p.prod_multiset_X_sub_C_dvd
  obtain ⟨q,hq⟩ := hh
  refine ⟨q,fun z => ?_⟩
  have he := congrArg (Polynomial.evalRingHom z) hq
  simp only [map_mul,map_prod,map_sub] at he
  simpa [poles] using he

theorem line_denominator {f : Vec d → ℂ} (hp : MvPolynomial.eval a p ≠ 0) {N : ℕ} {q : Polynomial ℂ}
    (h : ∀ z ∉ punctures p a v, f (line a v z) = q.eval z / poles (punctures p a v) z ^ N) :
    ∃ b : Polynomial ℂ, (fun z => f (line a v z) * MvPolynomial.eval (line a v z) p ^ N) =ᶠ[𝓝 0]
      fun z => b.eval z := by
  obtain ⟨b,hb⟩ := factor_poles (along p a v)
  have hz : 0 ∉ punctures p a v := (off_punctures hp v 0).mpr (by rwa [line_zero])
  refine ⟨q * b^N,?_⟩
  filter_upwards [(punctures p a v).finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with z ht
  have he : MvPolynomial.eval (line a v z) p = poles (punctures p a v) z * b.eval z :=
    (eval_along p a v z).symm.trans (hb z)
  rw [h z ht,he,mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero N ((poles_ne_zero _ _).mpr ht)),
    Polynomial.eval_mul,Polynomial.eval_pow]

theorem rational_of_line_growth {f : Vec d → ℂ} (hp : MvPolynomial.eval a p ≠ 0)
    (ha : ∀ x, MvPolynomial.eval x p ≠ 0 → AnalyticAt ℂ f x) {S : Set (Vec d)} (hs : ¬ IsMeagre S)
    (hl : ∀ v ∈ S, ∀ t ∈ punctures p a v, PowerBoundAt (f ∘ line a v) t)
    (hi : ∀ v ∈ S, PowerBoundInfinity (f ∘ line a v)) :
    ∃ (N : ℕ) (q : Pol d), ∀ x, MvPolynomial.eval x p ≠ 0 →
      f x = MvPolynomial.eval x q / MvPolynomial.eval x p ^ N := by
  refine rational_on_principal_open hp ha hs fun v hv => ?_
  have hf (z) (hz : z ∉ punctures p a v) : AnalyticAt ℂ (f ∘ line a v) z :=
    (ha _ ((off_punctures hp v z).mp hz)).comp (analyticAt_line a v z)
  obtain ⟨N,hN⟩ := rational_of_power_bounds hf (hl v hv) (hi v hv)
  obtain ⟨q,hq⟩ := hN (ContinuousLinearMap.id ℂ ℂ)
  exact ⟨N,line_denominator hp hq⟩

end ZilberPink.Fuchsian
