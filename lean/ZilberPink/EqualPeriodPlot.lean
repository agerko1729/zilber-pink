import ZilberPink.ADFFiniteness
import ZilberPink.DomainImageDimension
import ZilberPink.DomainPullback

/-!
# Testing period equality on the regular part of a curve image

One scalar coordinate on the regular image separates nearby
periods. Its relative holomorphicity suffices on every plot.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ)

include hl

theorem exists_equal_period_equation (hp : V.data.p (whole X) ≤ 1)
    {k : ℕ} {f g : Vec k → X} (hf : M.Plot f) (hg : M.Plot g)
    (hr : V.chosenPeriodMap hΓ (f 0) ∉ V.hodgeSingular hΓ) :
    ∃ b : Vec k → ℂ, AnalyticAt ℂ b 0 ∧ ∀ᶠ t in 𝓝 0,
      V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t) ↔ b t = 0 := by
  letI := V.t2Space_domain hs hΓ hl
  let P := V.hodgePeriodMap hΓ hs ∘ M.point
  let S := V.domainPeriodImage hΓ (V.hodgeDomain x) (whole X)
  have hS (z : X) : P z ∈ S := by
    unfold S
    rw [V.hodgePeriodImage_eq hΓ hs]
    exact ⟨_, mem_univ _, rfl⟩
  have hC (z : X) : P z ∈ closure S := subset_closure (hS z)
  have hP (v : Vec k → X) (hv : M.Plot v) : ContinuousAt (P ∘ v) 0 :=
    (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp hv.continuousAt_point
  have heq (t) : V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t) ↔ P (f t) = P (g t) :=
    (V.hodgePeriodMap_eq_iff hs hΓ ..).symm
  by_cases he : P (f 0) = P (g 0)
  swap
  · refine ⟨fun _ => 1, analyticAt_const, ?_⟩
    have hn := ((hP f hf).prodMk (hP g hg)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)
    filter_upwards [hn] with t ht
    exact (heq t).trans (iff_of_false ht one_ne_zero)
  let y := P (f 0)
  have hreg : ∃ l, Regular (closure S) y l := by
    change f 0 ∉ V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ at hr
    rw [V.domainSingular_preimage_eq hs hΓ] at hr
    by_contra hn
    exact hr ⟨hC _, hn⟩
  obtain ⟨l, hreg⟩ := hreg
  have hm : ∀ᶠ a in 𝓝 y, a ∈ closure S → a ∈ S := by
    filter_upwards [V.eventually_regular_period_le_one hs hΓ hl hp y] with a ha hm
    by_cases he : a = y
    · exact he.symm ▸ hS (f 0)
    exact (ha hm he).1
  have hd := V.regular_domainPeriodImage_dimension hs hΓ hl hreg hm
  have hsmall : l ≤ 1 := by omega
  clear hd
  obtain ⟨F,G,hF,_,_,_,_,hG,_⟩ := hreg
  have hfy : Tendsto (P ∘ f) (𝓝 0) (𝓝 y) := hP f hf
  have hgy : Tendsto (P ∘ g) (𝓝 0) (𝓝 y) := by
    rw [show y = P (g 0) from he]
    exact hP g hg
  have htest : ∀ᶠ t in 𝓝 0, V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t) ↔
      F (P (f t)) = F (P (g t)) := by
    filter_upwards [hfy.eventually hG, hgy.eventually hG] with t ht hu
    exact (heq t).trans ⟨congrArg F, fun h => (ht (hC _)).symm.trans ((congrArg G h).trans (hu (hC _)))⟩
  rcases (show l = 0 ∨ l = 1 by omega) with hz | hz
  · subst l
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    exact htest.mono fun _ h => iff_of_true (h.mpr (Subsingleton.elim ..)) rfl
  subst l
  let q := fun b => F b 0
  have hq : Holomorphic (closure S) y q := hF.comp (hC (f 0)) (analyticAt_pi_iff.mp analyticAt_id 0)
  obtain ⟨m, ⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl y
  obtain ⟨u, hu, hv⟩ := L.factors y L.mem _ q hq
  have hcoord (v : Vec k → X) (hv : M.Plot v) (he : P (v 0) = y) :
      AnalyticAt ℂ (fun t => u (L.coord (P (v t)))) 0 := by
    have hL' : Holomorphic univ (P (v 0)) L.coord := by rw [he]; exact L.holomorphic y L.mem
    have hL := V.germAnalytic_of_domainHolomorphic hs hΓ hl hL'
    exact hu.comp_of_eq (hL.plot hv) (congrArg L.coord he)
  refine ⟨_, (hcoord f hf rfl).fun_sub (hcoord g hg he.symm), ?_⟩
  filter_upwards [htest, hfy.eventually hv, hgy.eventually hv] with t ht h₁ h₂
  rw [sub_eq_zero]
  have h₁' : u (L.coord (P (f t))) = q (P (f t)) := h₁ (hC _)
  have h₂' : u (L.coord (P (g t))) = q (P (g t)) := h₂ (hC _)
  rw [h₁', h₂', ht]
  exact ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩

end ZilberPink.Coordinates.Variation
