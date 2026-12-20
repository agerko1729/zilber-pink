import ZilberPink.HeckeNullParallel
import ZilberPink.ComplexRational

/-!
# Descent of separated branches to the rationals

A projective relation among rational transformations
gives polynomial identities under every field automorphism.
The identities persist for real inputs and in particular
for rank-one matrices with an arbitrary image line.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter HeckeDrive
open scoped Topology
noncomputable section

theorem rational.fixed {M : Quad} (h : rational M) (σ : ℂ ≃+* ℂ) : σ ∘ M = M := by
  ext i
  obtain ⟨q,hq⟩ := h i
  simp only [Function.comp_apply,← hq,map_ratCast]

def RatLine (M : Quad) : Prop := ∃ N : Quad, rational N ∧ det N ≠ 0 ∧ Parallel N M

theorem RatLine.fixed {M : Quad} (h : RatLine M) (σ : ℂ ≃+* ℂ) : Parallel (σ ∘ M) M := by
  obtain ⟨N,hN,hd,c,hc⟩ := h
  have hn : c ≠ 0 := by intro he;simp [hc,he,det] at hd
  refine ⟨c / σ c,funext fun i => ?_⟩
  have hh := congrFun (hN.fixed σ) i
  simp only [Function.comp_apply,hc,Pi.smul_apply,smul_eq_mul,map_mul] at hh
  change σ (M i) = c / σ c * M i
  rw [div_mul_eq_mul_div,eq_div_iff ((map_ne_zero σ).mpr hn),mul_comm,hh]

theorem ratLine_of_fixed {M : Quad} (hd : det M ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, Parallel (σ ∘ M) M) : RatLine M := by
  obtain ⟨j,hj⟩ : ∃ i, M i ≠ 0 := by by_contra! he;simp [det,he] at hd
  refine ⟨(M j)⁻¹ • M,?_,by rw [det_scale];exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hj)) hd,_,rfl⟩
  intro i
  apply rational_of_fixed
  intro σ
  simp only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr hj) hj]
  have he := (h σ).minor i j
  exact he.trans (mul_comm _ _)

private theorem map_mul_quad (M N : Quad) (σ : ℂ ≃+* ℂ) : σ ∘ mul M N = mul (σ ∘ M) (σ ∘ N) := by
  ext i
  fin_cases i <;> simp [mul]

def sandwich (M N : Quad) (p : Param) := mul M (mul (param p) N)

private theorem param_real (i : Fin 4) (p : Param) : AnalyticAt ℝ (fun t => param t i) p := by
  have h₁ : AnalyticAt ℝ (fun t : Param => t.1) p := analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun t : Param => t.2.1) p := analyticAt_fst.comp analyticAt_snd
  have h₃ : AnalyticAt ℝ (fun t : Param => t.2.2) p := analyticAt_snd.comp analyticAt_snd
  fin_cases i
  · exact (Complex.ofRealCLM.analyticAt _).comp (h₁.add (h₂.mul h₃))
  · exact (Complex.ofRealCLM.analyticAt _).comp h₂
  · exact (Complex.ofRealCLM.analyticAt _).comp h₃
  · exact analyticAt_const

private theorem mul_real {M N : Param → Quad} {p : Param} (h : ∀ i, AnalyticAt ℝ (fun t => M t i) p)
    (k : ∀ i, AnalyticAt ℝ (fun t => N t i) p) (i : Fin 4) : AnalyticAt ℝ (fun t => mul (M t) (N t) i) p := by
  fin_cases i
  · exact ((h 0).mul (k 0)).add ((h 1).mul (k 2))
  · exact ((h 0).mul (k 1)).add ((h 1).mul (k 3))
  · exact ((h 2).mul (k 0)).add ((h 3).mul (k 2))
  · exact ((h 2).mul (k 1)).add ((h 3).mul (k 3))

private theorem sandwich_real (M N : Quad) (i : Fin 4) (p : Param) :
    AnalyticAt ℝ (fun t => sandwich M N t i) p :=
  mul_real (M := fun _ => M) (N := fun t => mul (param t) N) (fun _ => analyticAt_const)
    (mul_real (M := param) (N := fun _ => N) (p := p) (fun j => param_real j p) (fun _ => analyticAt_const)) i

private theorem minors {M N : Quad} {H : Set Param} {P : Param} (hp : P ∈ interior (closure H))
    (h : ∀ p ∈ H, Rational p ∧ RatLine (sandwich M N p)) (σ : ℂ ≃+* ℂ) (i j : Fin 4) (p : Param) :
    sandwich (σ ∘ M) (σ ∘ N) p i * sandwich M N p j = sandwich (σ ∘ M) (σ ∘ N) p j * sandwich M N p i := by
  let f := fun (i j : Fin 4) (p : Param) => sandwich (σ ∘ M) (σ ∘ N) p i * sandwich M N p j
  have ha (i j) : AnalyticOnNhd ℝ (f i j) univ := fun t _ => (sandwich_real _ _ i t).mul (sandwich_real _ _ j t)
  have hc (i j) : Continuous (f i j) := continuous_iff_continuousAt.mpr fun t => (ha i j t (mem_univ _)).continuousAt
  have he : closure H ⊆ {p | f i j p = f j i p} := by
    apply closure_minimal _ (isClosed_eq (hc _ _) (hc _ _))
    intro t ht
    obtain ⟨hr,ht'⟩ := h _ ht
    have hh : σ ∘ sandwich M N t = sandwich (σ ∘ M) (σ ∘ N) t := by
      simp only [sandwich,map_mul_quad,(rational_param hr).fixed σ]
    exact (hh ▸ ht'.fixed σ).minor i j
  exact (ha i j).eqOn_of_preconnected_of_eventuallyEq (ha j i) isPreconnected_univ (mem_univ P)
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hp) he) (mem_univ p)

private theorem rank_one {M N : Quad} {H : Set Param} {P : Param} (hp : P ∈ interior (closure H))
    (h : ∀ p ∈ H, Rational p ∧ RatLine (sandwich M N p)) (hn : det N ≠ 0) (σ : ℂ ≃+* ℂ) (v : ℝ) :
    Relates (mul (reverse M) (σ ∘ M)) v v := by
  let p : Param := (0,v,0)
  have hk : (σ (M 0) * (v:ℂ) + σ (M 1)) * (M 2 * (v:ℂ) + M 3) =
      (σ (M 2) * (v:ℂ) + σ (M 3)) * (M 0 * (v:ℂ) + M 1) := by
    by_cases hz : N 2 = 0
    · have h₃ : N 3 ≠ 0 := by intro he;simp [det,hz,he] at hn
      have he := minors hp h σ 1 3 p
      simp [sandwich,mul,param,p] at he
      apply mul_right_cancel₀ (mul_ne_zero ((map_ne_zero σ).mpr h₃) h₃)
      linear_combination he
    have he := minors hp h σ 0 2 p
    simp [sandwich,mul,param,p] at he
    apply mul_right_cancel₀ (mul_ne_zero ((map_ne_zero σ).mpr hz) hz)
    linear_combination he
  simp [Relates,denom,mul,reverse]
  linear_combination -hk

theorem descend {M N : Quad} (hm : det M ≠ 0) (hn : det N ≠ 0) {H : Set Param} {P : Param}
    (hp : P ∈ interior (closure H)) (h : ∀ p ∈ H, Rational p ∧ RatLine (sandwich M N p)) : RatLine M := by
  apply ratLine_of_fixed hm
  intro σ
  have he := rank_one hp h hn σ
  exact parallel_of_fixed hm (by norm_num [Distinct]) (he 0) (he 1) (he 2)

end
end ZilberPink.Legendre.HeckeNull
