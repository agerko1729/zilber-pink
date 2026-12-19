import ZilberPink.CycloCover
import ZilberPink.AAVContinue

/-!
# A single irreducible equation for a holomorphic algebraic branch
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open Filter
open scoped Topology

variable {E : CoeffField} {g : ℂ → ℂ} {U : Set ℂ}

def relation (U : Set ℂ) (g : ℂ → ℂ) (F : Polynomial (Polynomial E)) : Prop :=
  ∀ x ∈ U, (atValue F x).eval (g x) = 0

theorem analytic_eval (F : Polynomial (Polynomial E)) {x : ℂ} (h : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun t => (atValue F t).eval (g t)) x := by
  simp only [atValue,eval_map,eval₂_eq_sum_range]
  refine Finset.analyticAt_fun_sum _ (fun i _ => AnalyticAt.mul ?_ (h.pow _))
  change AnalyticAt ℂ (fun t => (F.coeff i).eval₂ (algebraMap E ℂ) t) x
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)

theorem relation_factor (ho : IsOpen U) (hc : IsPreconnected U) (hg : AnalyticOnNhd ℂ g U)
    {F G : Polynomial (Polynomial E)} (h : relation U g (F*G)) : relation U g F ∨ relation U g G := by
  by_cases he : relation U g F
  · exact Or.inl he
  right
  unfold relation at he
  push Not at he
  obtain ⟨x,hx,he⟩ := he
  let f := fun y => (atValue G y).eval (g y)
  have hf : AnalyticOnNhd ℂ f U := fun y hy => analytic_eval G (hg y hy)
  have hz : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [ho.mem_nhds hx,(analytic_eval F (hg x hx)).continuousAt.eventually_ne he] with y hy he
    have hh := h y hy
    rw [atValue,Polynomial.map_mul,eval_mul,mul_eq_zero] at hh
    exact hh.resolve_left he
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hz

theorem exists_irreducible_monic {R : Polynomial (Polynomial E) → Prop}
    (h₁ : ¬ R 1) (hm : ∀ F G, R (F*G) → R F ∨ R G)
    (h : ∃ F, F.Monic ∧ R F) : ∃ F, CycloSpecialization.Cover F ∧ R F := by
  classical
  obtain ⟨q,hq,hq'⟩ := h
  have he : ∃ d, ∃ F : Polynomial (Polynomial E), F.Monic ∧ R F ∧ F.natDegree = d :=
    ⟨_,q,hq,hq',rfl⟩
  obtain ⟨F,hf,hf',hd⟩ := Nat.find_spec he
  have hn : F ≠ 1 := fun hh => h₁ (hh ▸ hf')
  have hpos : 0 < F.natDegree := Nat.pos_of_ne_zero (fun hh => hn (eq_one_of_monic_natDegree_zero hf hh))
  refine ⟨F,⟨hf,hpos,hf.irreducible_iff_natDegree.mpr ⟨hn,fun a b ha hb hab => ?_⟩⟩,hf'⟩
  have hd' := congrArg Polynomial.natDegree hab
  rw [natDegree_mul ha.ne_zero hb.ne_zero,hd] at hd'
  rcases hm a b (hab.symm ▸ hf') with h|h
  · have hle := Nat.find_min' he ⟨a,ha,h,rfl⟩
    exact Or.inr (by omega)
  have hle := Nat.find_min' he ⟨b,hb,h,rfl⟩
  exact Or.inl (by omega)

theorem exists_cover (ho : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty)
    (hg : AnalyticOnNhd ℂ g U) (h : ∃ F : Polynomial (Polynomial E), F.Monic ∧ relation U g F) :
    ∃ F : Polynomial (Polynomial E), CycloSpecialization.Cover F ∧ relation U g F := by
  refine exists_irreducible_monic ?_ (fun _ _ => relation_factor ho hc hg) h
  obtain ⟨x,hx⟩ := hne
  intro hh
  simpa [atValue] using hh x hx

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
