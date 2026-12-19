import ZilberPink.WeierstrassDivision
import ZilberPink.WeierstrassRemainder

/-! # Testing the order in one variable of a holomorphic family -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Coordinates.Weierstrass Filter Module
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {a : E} {m : ℕ} {f : E × ℂ → ℂ}

theorem taylor (hf : AnalyticAt ℂ f (a,0)) (m : ℕ) :
    ∃ (R : E → Vec m) (U : E × ℂ → ℂ), AnalyticAt ℂ R a ∧ AnalyticAt ℂ U (a,0) ∧
      ∀ᶠ t in 𝓝 (a,0), f t = lower (R t.1) t.2 + t.2^m * U t := by
  let d := finrank ℂ E
  let e : E ≃L[ℂ] Vec d := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let A := fun t : Vec d × ℂ => (a+e.symm t.1,t.2)
  have hA : AnalyticAt ℂ A 0 := (analyticAt_const.add ((e.symm.analyticAt _).comp analyticAt_fst)).prod analyticAt_snd
  obtain ⟨R,U,hR,hU,he⟩ := division (m := m) (hf.comp_of_eq hA (by simp [A]))
  let B := fun x => (e (x-a),(0:Vec m))
  let C := fun t : E × ℂ => (B t.1,t.2)
  have hB : AnalyticAt ℂ B a := ((e.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).prod analyticAt_const
  have hC : AnalyticAt ℂ C (a,0) := (hB.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hb : B a = 0 := by simp [B]
  have hc : C (a,0) = 0 := by simp [C,hb]
  refine ⟨R ∘ B,U ∘ C,hR.comp_of_eq hB hb,hU.comp_of_eq hC hc,?_⟩
  have ht : Tendsto C (𝓝 (a,0)) (𝓝 0) := hc ▸ hC.continuousAt
  filter_upwards [ht.eventually he] with t ht
  simpa only [Function.comp_apply,C,B,A,ContinuousLinearEquiv.symm_apply_apply,add_sub_cancel,Prod.mk.eta,monic_zero] using ht

omit [FiniteDimensional ℂ E] in
theorem order_iff_zero {c : Vec m} {u g : ℂ → ℂ} (hf : AnalyticAt ℂ g 0) (hu : AnalyticAt ℂ u 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), g z = lower c z + z^m * u z) :
    (m:ℕ∞) ≤ analyticOrderAt g 0 ↔ c = 0 := by
  rw [natCast_le_analyticOrderAt hf]
  constructor
  · rintro ⟨v,hv,h⟩
    have hd : ∀ᶠ z in 𝓝 (0:ℂ), lower c z * 1 = z^m * (v z - u z) := by
      filter_upwards [he,h] with z hz h
      rw [sub_zero,smul_eq_mul] at h
      rw [mul_one,mul_sub,← h,hz,add_sub_cancel_right]
    exact (lower_zero_of_divisible c continuousAt_const one_ne_zero (hv.continuousAt.sub hu.continuousAt)
      (hd.filter_mono nhdsWithin_le_nhds)).1
  intro hc
  refine ⟨u,hu,?_⟩
  simpa only [hc,lower_zero,zero_add,sub_zero,smul_eq_mul] using he

theorem taylor_test (hf : AnalyticAt ℂ f (a,0)) (m : ℕ) :
    ∃ (R : E → Vec m) (U : E × ℂ → ℂ), AnalyticAt ℂ R a ∧ AnalyticAt ℂ U (a,0) ∧
      (∀ᶠ t in 𝓝 (a,0), f t = lower (R t.1) t.2 + t.2^m * U t) ∧
      ∀ᶠ x in 𝓝 a, ((m:ℕ∞) ≤ analyticOrderAt (fun z : ℂ => f (x,z)) 0 ↔ R x = 0) := by
  obtain ⟨R,U,hR,hU,he⟩ := taylor hf m
  refine ⟨R,U,hR,hU,he,?_⟩
  have ht : Tendsto (fun x : E => (x,(0:ℂ))) (𝓝 a) (𝓝 (a,0)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually he.eventually_nhds,ht.eventually hf.eventually_analyticAt,ht.eventually hU.eventually_analyticAt]
    with x he hf hU
  have hx : AnalyticAt ℂ (fun z : ℂ => (x,z)) 0 := analyticAt_const.prod analyticAt_id
  exact order_iff_zero (hf.comp hx) (hU.comp hx) (hx.continuousAt.eventually he)

end
end ZilberPink.ComplexGerms.LocalBranch
