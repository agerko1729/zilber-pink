import ZilberPink.BBTIndexProjection

/-!
# Polynomial growth and ordinary analytic germs on a finite projection
-/

namespace ZilberPink.RiemannCover
open PathCover Filter Set Function Topology
noncomputable section

namespace Grows
variable {Ω : Type} {z f : Ω → ℂ}

theorem pow (h : Grows z f) (n : ℕ) : Grows z (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using Grows.const z 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type} (s : Finset ι) {F : ι → Ω → ℂ} (hf : ∀ i ∈ s, Grows z (F i)) :
    Grows z (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Grows.const z 0
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem eval (h : Grows z f) (p : Polynomial ℂ) : Grows z (fun x => p.eval (f x)) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Grows.sum _ fun i _ => (Grows.const z _).mul (h.pow i)

end Grows

namespace LineProjection
variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω)

def Germ (f : Ω → ℂ) (x : Ω) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g (B.j x) ∧ f =ᶠ[𝓝 x] g ∘ B.j

structure Controlled (f : Ω → ℂ) : Prop where
  continuous : Continuous f
  germ : ∀ x ∈ B.good, B.Germ f x
  growth : Grows B.j f

variable {B} {x : Ω} {f g : Ω → ℂ}

theorem Germ.continuousAt (hf : B.Germ f x) : ContinuousAt f x := by
  obtain ⟨a,ha,he⟩ := hf
  exact (ha.continuousAt.comp_of_eq B.proper.continuous.continuousAt rfl).congr_of_eventuallyEq he

theorem Germ.polynomial {ι : Type} [Finite ι] {v : ι → Ω → ℂ}
    (h : ∀ i, B.Germ (v i) x) (p : MvPolynomial ι ℂ) :
    B.Germ (fun x => MvPolynomial.eval (fun i => v i x) p) x := by
  choose g hg he using h
  refine ⟨_,AnalyticAt.aeval_mvPolynomial hg p,?_⟩
  filter_upwards [eventually_all.mpr he] with y hy
  exact congrArg (fun t => MvPolynomial.eval t p) (funext hy)

theorem Controlled.polynomial {ι : Type} [Finite ι] {v : ι → Ω → ℂ}
    (h : ∀ i, B.Controlled (v i)) (p : MvPolynomial ι ℂ) :
    B.Controlled (fun x => MvPolynomial.eval (fun i => v i x) p) :=
  ⟨p.continuous_eval.comp (continuous_pi fun i => (h i).continuous),
    fun y hy => Germ.polynomial (fun i => (h i).germ y hy) p,
    Grows.polynomial (fun i => (h i).growth) p⟩

theorem Germ.mul (h : B.Germ f x) (k : B.Germ g x) : B.Germ (fun y => f y * g y) x := by
  obtain ⟨_,ha,he⟩ := h
  obtain ⟨_,hb,hf⟩ := k
  exact ⟨_,ha.mul hb,he.mul hf⟩

theorem Controlled.pow (h : B.Controlled f) (n : ℕ) : B.Controlled (fun x => f x ^ n) := by
  refine ⟨h.continuous.pow n,fun x hx => ?_,h.growth.pow n⟩
  obtain ⟨g,hg,he⟩ := h.germ x hx
  exact ⟨fun t => g t^n,hg.pow n,he.mono fun _ h => congrArg (· ^ n) h⟩

theorem controlled_j (B : LineProjection Ω) : B.Controlled B.j :=
  ⟨B.proper.continuous,fun _ _ => ⟨id,analyticAt_id,.rfl⟩,Grows.coord _⟩

variable [T2Space Ω]

theorem Germ.chart {u : B.good} (h : B.Germ f u.val) :
    AnalyticAt ℂ (f ∘ Subtype.val ∘ (B.sheets.A.chart u).lift) (B.π u).val := by
  let L := B.sheets.A.chart u
  have hu := B.sheets.A.mem u
  have ht : (B.π u).val ∈ L.domain := L.project hu
  have hc : Tendsto (Subtype.val ∘ L.lift) (𝓝 (B.π u).val) (𝓝 u.val) := by
    have hh : L.lift (B.π u).val = u := L.recover hu
    simpa only [comp_apply,hh] using (continuous_subtype_val.comp L.cont).tendsto (B.π u).val
  obtain ⟨g,hg,he⟩ := h
  apply hg.congr
  filter_upwards [hc.eventually he,L.open_domain.eventually_mem ht] with t he ht
  exact ((congrArg g (L.proj t ht)).symm.trans he.symm)

theorem Controlled.restrict (h : B.Controlled f) : B.sheets.Controlled (f ∘ Subtype.val) :=
  ⟨fun u => (h.germ _ u.property).chart,h.growth.pull _⟩

end LineProjection
end
end ZilberPink.RiemannCover
