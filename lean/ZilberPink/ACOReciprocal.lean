import ZilberPink.ACOLocal
import ZilberPink.ACOJets

/-!
# Reciprocal radial coordinates

Inverting the parameter on a radial line sends intersections near
infinity to bounded vertical coordinates. The denominator of the
defining open set becomes a polynomial after clearing powers.
-/

namespace ZilberPink.Coordinates.Radial

open Filter Set MvPolynomial
open scoped Topology

noncomputable section

variable {d : ℕ} {S : Set (Vec d)} {x : Vec d} {p : MvPolynomial (Fin d) ℂ}

def point (x : Vec d) (u : Vec d × ℂ) : Vec d := x + u.2⁻¹ • u.1

def reciprocal (x : Vec d) (S : Set (Vec d)) : Set (Vec d × ℂ) :=
  {u | u.2 ≠ 0 ∧ point x u ∈ S}

private theorem clear (x : Vec d) (p : MvPolynomial (Fin d) ℂ) :
    ∃ (P : MvPolynomial (Fin (d+1)) ℂ) (n : ℕ),
      ∀ u : Vec d × ℂ, u.2 ≠ 0 → value P u = u.2 ^ n * eval (point x u) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,0,by simp [value]⟩
  | add p q hp hq =>
    obtain ⟨P,m,hP⟩ := hp
    obtain ⟨Q,n,hQ⟩ := hq
    refine ⟨X 0 ^ n * P + X 0 ^ m * Q,m+n,fun u hu => ?_⟩
    simp only [value,map_add,map_mul,map_pow,eval_X,Fin.cons_zero,pow_add]
    change u.2^n * value P u + u.2^m * value Q u = _
    rw [hP u hu,hQ u hu]
    ring
  | mul_X p i hp =>
    obtain ⟨P,m,hP⟩ := hp
    refine ⟨P * (C (x i) * X 0 + X i.succ),m+1,fun u hu => ?_⟩
    simp only [value,map_add,map_mul,eval_C,eval_X,Fin.cons_zero,Fin.cons_succ,pow_succ]
    change value P u * (x i * u.2 + u.1 i) = _
    rw [hP u hu]
    have he : x i * u.2 + u.1 i = u.2 * point x u i := by
      simp [point,mul_add,hu,mul_comm (x i)]
    rw [he]
    ring

theorem exists_family (hs : ∀ y ∈ S, eval y p ≠ 0)
    (he : ∀ y, eval y p ≠ 0 → ∃ f : Vec d → ℂ, AnalyticAt ℂ f y ∧
      ∀ᶠ z in 𝓝 y, z ∈ S ↔ f z = 0)
    (hx : eval x p ≠ 0) (hn : x ∉ S)
    (hf : ∀ v : Vec d, {z : ℂ | x + z • v ∈ S}.Finite) :
    ∃ D : MvPolynomial (Fin (d+1)) ℂ, Family (reciprocal x S) (value D) := by
  obtain ⟨P,n,hP⟩ := clear x p
  let D := X 0 * P
  have hD (u) : value D u ≠ 0 ↔ u.2 ≠ 0 ∧ eval (point x u) p ≠ 0 := by
    have h : value D u = u.2 * value P u := by simp [value,D]
    rw [h,mul_ne_zero_iff]
    by_cases h₀ : u.2 = 0
    · simp [h₀]
    rw [hP u h₀,mul_ne_zero_iff]
    simp [h₀]
  refine ⟨D,analytic_value D,fun u hu => (hD _).mpr ⟨hu.1,hs _ hu.2⟩,?_,?_,?_⟩
  · intro u hu
    obtain ⟨hu,hv⟩ := (hD u).mp hu
    obtain ⟨f,hf,hh⟩ := he _ hv
    have ha : AnalyticAt ℂ (point x) u := analyticAt_const.add ((analyticAt_snd.inv hu).smul analyticAt_fst)
    refine ⟨f ∘ point x,hf.comp ha,?_⟩
    filter_upwards [continuousAt_snd.eventually_ne hu,ha.continuousAt.tendsto.eventually hh] with v hv hh
    exact ⟨fun h => hh.mp h.2,fun h => ⟨hv,hh.mpr h⟩⟩
  · intro v
    have h : ((fun z : ℂ => z⁻¹) ⁻¹' {z : ℂ | x + z • v ∈ S}).Finite :=
      (hf v).preimage inv_injective.injOn
    exact h.subset fun _ h => h.2
  obtain ⟨f,ha,hh⟩ := he x hx
  have h₀ : f x ≠ 0 := fun hf => hn (hh.self_of_nhds.mpr hf)
  have hnear : ∀ᶠ y in 𝓝 x, y ∉ S :=
    (hh.and (ha.continuousAt.eventually_ne h₀)).mono fun _ h hs => h.2 (h.1.mp hs)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r⁻¹,inv_pos.mpr hr,fun u hu => ?_⟩
  have hdist : r ≤ dist (point x u) x := le_of_not_gt fun hlt => hball hlt hu.2
  rw [dist_eq_norm,point,add_sub_cancel_left,norm_smul,norm_inv] at hdist
  have hb := (le_inv_mul_iff₀ (norm_pos_iff.mpr hu.1)).mp hdist
  apply (le_inv_mul_iff₀ hr).mpr
  linarith

end
end ZilberPink.Coordinates.Radial
