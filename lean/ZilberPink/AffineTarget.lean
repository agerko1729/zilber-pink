import ZilberPink.PGSmooth
import ZilberPink.AALDescent
import ZilberPink.ProjectiveDensity
import ZilberPink.ZariskiDensity

/-!
# Algebraic equations on the standard affine chart of projective space
-/

noncomputable section

namespace ZilberPink.Coordinates.Ambient

open Set Function Filter ProjectiveModel
open scoped Topology

variable {d : ℕ}

abbrev target (d : ℕ) := obj (d+1) (Nat.zero_lt_succ d)

private theorem cons_ne (v : Vec d) : Fin.cons 1 v ≠ (0 : Vec (d+1)) :=
  fun he => one_ne_zero (congrFun he 0)

def embed (v : Vec d) : Space (d+1) := ofVector _ (cons_ne v)

theorem chart_embed (v : Vec d) :
    (model (d+1)).rep (embed v) 0 ≠ 0 ∧ (model (d+1)).chart 0 (embed v) = Fin.cons 1 v := by
  obtain ⟨c,hc,he⟩ := rep_ofVector _ (cons_ne v)
  change rep (embed v) = c • Fin.cons 1 v at he
  have hj : rep (embed v) 0 = c := by simp [he]
  refine ⟨hj.trans_ne hc,funext fun k => ?_⟩
  change rep (embed v) k / rep (embed v) 0 = _
  rw [hj,he]
  exact mul_div_cancel_left₀ _ hc

theorem embed_injective : Injective (embed : Vec d → _) := by
  intro x y he
  have h := congrArg ((model (d+1)).chart 0) he
  rw [(chart_embed x).2,(chart_embed y).2] at h
  exact congrArg Fin.tail h

theorem embed_equivariant (σ : ArithmeticAut) (v : Vec d) :
    embed (σ ∘ v) = (stable (d+1)).act σ (embed v) := by
  obtain ⟨h,he⟩ := (stable (d+1)).chart_act σ (chart_embed v).1
  apply (model (d+1)).eq_of_chart_eq (chart_embed _).1 h
  rw [he,(chart_embed v).2,(chart_embed _).2]
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (map_one σ).symm

theorem continuous_embed : Continuous ((model (d+1)).point ∘ embed) := by
  apply continuous_iff_continuousAt.mpr
  intro x U hU
  let M := model (d+1)
  obtain ⟨V,hV,hsub⟩ := ((M.eventually_point_iff (embed x) (· ∈ U)).mp hU).in_chart (chart_embed x).1
  rw [(chart_embed x).2] at hV
  have hc : Continuous (fun v : Vec d => (Fin.cons 1 v : Vec (d+1))) := by fun_prop
  change ∀ᶠ y in 𝓝 x, M.point (embed y) ∈ U
  filter_upwards [hc.continuousAt hV] with y hy
  exact hsub _ (chart_embed y).1 ((chart_embed y).2.symm ▸ hy)

theorem exists_affine_test {A : Set (Space (d+1))} (hc : IsClosed A) (hn : A ≠ univ)
    (hs : ∀ σ, MapsTo ((stable (d+1)).act σ) A A) :
    ∃ p : PrimeChart.Pol d, p ≠ 0 ∧ PrimeChart.ArithmeticProjection.Algebraic p ∧
      ∀ v, embed v ∈ A → MvPolynomial.eval v p = 0 := by
  haveI := irreducible (Nat.zero_lt_succ d)
  let M := model (d+1)
  let Y := whole (Space (d+1))
  have hj : ∃ x ∈ (Y : Set _), M.rep x 0 ≠ 0 := ⟨embed 0,mem_univ _,(chart_embed 0).1⟩
  obtain ⟨q,hq,he⟩ := M.exists_chart_separator hj hc (fun h => hn (eq_univ_of_univ_subset h))
  let Q := MvPolynomial.finSuccEquiv ℂ d q
  let f := Q.eval 1
  have hf (v : Vec d) : MvPolynomial.eval v f = MvPolynomial.eval (Fin.cons 1 v) q := by
    rw [← (MvPolynomial.finSuccEquiv ℂ d).symm_apply_apply q,PrimeChart.eval_cons]
    change MvPolynomial.eval v (Q.eval 1) = Q.eval₂ (MvPolynomial.eval v) 1
    simp
  have hne : f ≠ 0 := by
    intro h
    apply hq
    apply (M.mem_chartPrime 0 Y hj q).mpr
    intro x _ hx
    have hh : M.chart 0 x = Fin.cons 1 (Fin.tail (M.chart 0 x)) := by
      nth_rw 1 [← Fin.cons_self_tail (M.chart 0 x)]
      rw [show M.chart 0 x 0 = 1 from div_self hx]
    rw [hh,← hf,h,map_zero]
  have hi : PrimeChart.ArithmeticProjection.Invariant (embed ⁻¹' A) := by
    intro σ v hv
    change embed (σ ∘ v) ∈ A
    rw [embed_equivariant]
    exact hs σ hv
  obtain ⟨p,hp,hpn,hval⟩ := hi.nonzero_equation hne (fun v hv => by
    rw [hf,← (chart_embed v).2]; exact he (embed v) hv (chart_embed v).1)
  exact ⟨p,hpn,hp,hval⟩

end ZilberPink.Coordinates.Ambient
end
