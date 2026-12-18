import ZilberPink.MonicFamily
import ZilberPink.FiniteProjection

/-!
# Tracking a tuple of integral coordinates through a finite fiber

Bounds for the roots give a common compact set. A function
separating one tuple in the initial fiber then controls the
entire tuple under sufficiently small perturbations.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {d n : ℕ} {f : Fin n → Polynomial (Pol d)}

private theorem continuous_specialization {X : Type} [TopologicalSpace X]
    {u : X → Vec d} {v : X → ℂ} (hu : Continuous u) (hv : Continuous v) (p : Polynomial (Pol d)) :
    Continuous (fun x => p.eval₂ (MvPolynomial.eval (u x)) (v x)) := by
  simp_rw [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun j _ => ((p.coeff j).continuous_eval.comp hu).mul (hv.pow j)

theorem roots_near_tuple (hm : ∀ i, (f i).Monic) {t : Vec d} {x : Vec n} {q : Pol n}
    (hs : ∀ y, (∀ i, (f i).eval₂ (MvPolynomial.eval t) (y i) = 0) →
      MvPolynomial.eval y q = MvPolynomial.eval x q → y = x)
    {U : Set (Vec n)} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 (MvPolynomial.eval x q), ∀ᶠ v in 𝓝 t, ∀ y : Vec n,
      (∀ i, (f i).eval₂ (MvPolynomial.eval v) (y i) = 0) → MvPolynomial.eval y q ∈ V → y ∈ U := by
  choose K hK hbound using fun i => roots_bounded_near (hm i) t
  have hb := eventually_all.mpr hbound
  let S := univ.pi K
  have hc : IsCompact S := isCompact_univ_pi hK
  let P := fun (u : Vec d × ℂ) (y : Vec n) =>
    (∀ i, (f i).eval₂ (MvPolynomial.eval u.1) (y i) = 0) → MvPolynomial.eval y q = u.2 → y ∈ U
  let a := (t, MvPolynomial.eval x q)
  have he : ∀ᶠ u in 𝓝 a, ∀ y ∈ S, P u y := by
    apply hc.eventually_forall_of_forall_eventually
    intro y _
    by_cases hr : ∀ i, (f i).eval₂ (MvPolynomial.eval t) (y i) = 0
    · by_cases hq : MvPolynomial.eval y q = MvPolynomial.eval x q
      · rw [hs _ hr hq]
        exact (continuous_snd.tendsto (a, x)).eventually hU |>.mono fun _ h _ _ => h
      · have hf : Continuous (fun z : (Vec d × ℂ) × Vec n => MvPolynomial.eval z.2 q - z.1.2) :=
          (q.continuous_eval.comp continuous_snd).sub continuous_fst.snd
        filter_upwards [hf.continuousAt.eventually_ne (x := (a, y)) (sub_ne_zero.mpr hq)] with z hz _ he
        exact (hz (sub_eq_zero.mpr he)).elim
    · push Not at hr
      obtain ⟨i, hi⟩ := hr
      have hf : Continuous (fun z : (Vec d × ℂ) × Vec n =>
          (f i).eval₂ (MvPolynomial.eval z.1.1) (z.2 i)) :=
        continuous_specialization continuous_fst.fst ((continuous_apply i).comp continuous_snd) (f i)
      filter_upwards [hf.continuousAt.eventually_ne (x := (a, y)) hi] with z hz h _
      exact (hz (h i)).elim
  obtain ⟨T, hT, V, hV, h⟩ := mem_nhds_prod_iff.mp he
  refine ⟨V, hV, ?_⟩
  filter_upwards [hT, hb] with v hv hb y hy hq
  exact h (show (v, MvPolynomial.eval y q) ∈ T ×ˢ V from ⟨hv, hq⟩) y
    (fun i _ => hb i _ (hy i)) hy rfl

end ZilberPink.PrimeChart
