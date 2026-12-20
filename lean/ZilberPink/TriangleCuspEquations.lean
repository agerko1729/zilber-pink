import ZilberPink.AffinePointPolynomial
import ZilberPink.BBTLegendreTarget
import ZilberPink.UFImageDimension
import ZilberPink.EllipticFactorFiber
import ZilberPink.CuspBalanceHecke

/-!
# Equations on a list of modular invariants
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set Coordinates AffineLine MvPolynomial
noncomputable section

abbrev target (k : ℕ) := AffinePrincipal.obj (1 : PrimeChart.Pol k) one_ne_zero

def into {k : ℕ} (u : Vec k) : (target k).X := AffinePrincipal.into 1 ⟨u,by simp [AffinePrincipal.region]⟩

variable {S : ModelObj} {k : ℕ} {f : Fin k → S.X → Space twice}

def js (f : Fin k → S.X → Space twice) (x : S.X) : Vec k := fun i => jInvariant (coord (f i x))

private theorem scalar_ratio {g : S.X → Space ∅} (h : S.M.RegularInCharts JTarget g)
    {x : S.X} {i : Fin S.n} (hi : S.M.rep x i ≠ 0) :
    ∃ (U : Set S.X) (A B : PrimeChart.Pol S.n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      eval (S.M.chart i y) B ≠ 0 ∧ coord (g y) = eval (S.M.chart i y) A / eval (S.M.chart i y) B := by
  obtain ⟨U,j,P,D,ho,hx,he⟩ := h.source_chart hi
  refine ⟨U,P 1 * D 0,D 1 * P 0,ho,hx,fun y hy => ?_⟩
  obtain ⟨_,hh,hr⟩ := he y hy
  obtain ⟨hP,hp⟩ := hr 0
  obtain ⟨hD,hd⟩ := hr 1
  have hn : JTarget.chart j (g y) 0 ≠ 0 := div_ne_zero one_ne_zero hh
  have hn' : eval (S.M.chart i y) (P 0) ≠ 0 := fun he => hn (by rw [hp,he,zero_div])
  have ht : JTarget.chart j (g y) 1 / JTarget.chart j (g y) 0 = coord (g y) := by
    change (coord _ / _) / (1 / _) = _
    rw [div_div_div_cancel_right₀ hh,div_one]
  rw [map_mul,map_mul,←ht,hp,hd]
  exact ⟨mul_ne_zero hD hn',by field_simp⟩

variable (hf : ∀ i, S.M.RegularInCharts Factors.line.M (f i))
include hf

theorem regular_js : S.M.RegularInCharts (target k).M (into ∘ js f) := by
  intro x
  obtain ⟨_,i,_,_,_,_,hx,h⟩ := S.M.regular_id x
  have hi := (h x hx).1
  choose U A B ho hu he using fun j => scalar_ratio (regular_jMap.comp (hf j)) hi
  let V := {y | S.M.rep y i ≠ 0} ∩ ⋂ j, U j
  refine ⟨V,i,(0:Fin (k+1)),Fin.cons 1 A,Fin.cons 1 B,(S.M.isOpen_chartDomain i).inter (isOpen_iInter_of_finite ho),
    ⟨hi,mem_iInter.mpr hu⟩,fun y hy => ?_⟩
  refine ⟨hy.1,AffinePrincipal.nonzero _ _,?_⟩
  have ht : (target k).M.chart (0:Fin (k+1)) ((into ∘ js f) y) = Fin.cons 1 (js f y) := AffinePrincipal.chart_into _ _
  rw [ht]
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  simp only [Fin.cons_succ]
  exact he l y (mem_iInter.mp hy.2 l)

theorem closed_js {i : Fin k} (c : ℂ) : IsClosed {x : S.X | js f x i = c} := by
  letI := JTarget.t1
  let b : Space ∅ := of c (by simp)
  have he : {x : S.X | js f x i = c} = (jMap ∘ f i) ⁻¹' {b} := by
    ext x
    exact ⟨fun h => coord_injective h,fun h => congrArg coord h⟩
  rw [he]
  exact isClosed_singleton.preimage (regular_jMap.comp (hf i)).continuous

theorem closed_pair {N : ℕ} (hn : 0 < N) (i j : Fin k) :
    IsClosed {x : S.X | CM.Correspondence N (js f x i) (js f x j)} := by
  obtain ⟨P,hP⟩ := CM.exists_correspondence_equation hn
  let Q := P.eval₂ (Polynomial.eval₂RingHom (C : ℂ →+* PrimeChart.Pol k) (X i)) (X j)
  have he (v : Vec k) : eval v Q = AtInfinity.value P (v j) (v i) := by
    have hh : (eval v).comp (Polynomial.eval₂RingHom (C : ℂ →+* PrimeChart.Pol k) (X i)) =
        Polynomial.evalRingHom (v i) := by
      ext <;> simp
    unfold Q AtInfinity.value
    rw [Polynomial.hom_eval₂,hh,eval_X]
  have h := (AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero Q).preimage (regular_js hf).continuous
  simpa only [preimage_setOf_eq,Function.comp_apply,into,AffinePrincipal.back_into,he,←hP] using h

theorem exists_j_relation {Y : Subvariety S.X} (hd : sdim Y < k) :
    ∃ P : PrimeChart.Pol k, P ≠ 0 ∧ ∀ x ∈ (Y : Set S.X), eval (js f x) P = 0 := by
  let h := regular_js hf
  let Z := h.imageClosure Y
  have hn : (Z : Set (target k).X) ≠ univ := by
    intro he
    have heq : Z = whole (target k).X := SetLike.coe_injective he
    have hs : sdim Z < k := (h.sdim_imageClosure_le Y).trans_lt hd
    rw [heq,show sdim (whole (target k).X) = k from AffinePrincipal.dimension _ _] at hs
    exact lt_irrefl _ hs
  obtain ⟨P,hp,he⟩ := AffinePrincipal.exists_separator _ _ Z.isClosed hn
  refine ⟨P,hp,fun x hx => ?_⟩
  have ht := he (into (js f x)) (subset_closure ⟨x,hx,rfl⟩)
  simpa only [into,AffinePrincipal.back_into] using ht

end
end ZilberPink.Legendre.TriangleCusp
