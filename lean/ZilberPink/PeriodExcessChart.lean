import ZilberPink.PeriodExcessLift
import ZilberPink.PeriodExcessJoint
import ZilberPink.SPProductPlot
import ZilberPink.PeriodCoordinateRanks

/-!
# An analytic rank calculation gives uniform separation on a Zariski open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open Module PeriodExcess
namespace ProjectiveModel

variable [IrreducibleSpace X] {x : X} {d k l : ℕ}
  (A : M.ImmersedPlot (whole X) x d) {R : Set (M.Product M)} {F : X → Vec k}

theorem ImmersedPlot.open_joint (hR : IsClosed R) (ha : M.GermAnalytic F x)
    (he : ∀ u v, Product.mk u v ∈ R → F u = F v)
    (hr : ∃ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range + l = d) :
    ∃ (q : Fin l → Fin n) (U : Set X), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, M.rep y A.j ≠ 0 ∧
      M.Near y (fun u => Product.mk u y ∈ R → M.chart A.j u ∘ q = M.chart A.j y ∘ q → u = y) := by
  let B := M.chart A.j ∘ A.g
  let p := A.q ∘ M.chart A.j
  have hB : AnalyticAt ℂ B 0 := A.plot.analytic_chart A.chart.self_of_nhds
  have hF : AnalyticAt ℂ (F ∘ A.g) 0 := (A.center.symm ▸ ha).plot A.plot
  have hi : ∀ᶠ t in 𝓝 0, Injective (fderiv ℂ B t) :=
    hB.fderiv.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds A.immersed)
  have hp := A.toLocalPlot.germAnalytic_parameters
  have ht' {P : X → Prop} (h : M.Near x P) : ∀ᶠ t in 𝓝 0, P (A.g t) :=
    A.plot.eventually_of_near (A.center.symm ▸ h)
  have hn := ht' (hp.near.and A.recovers.near)
  obtain ⟨t,ht,hf,hb,hi,h₀,⟨hy,hp⟩⟩ :=
    (hr.and_eventually (hF.eventually_analyticAt.and (hB.eventually_analyticAt.and
      (hi.and (A.eventually_parameters.and hn))))).exists
  obtain ⟨q,W,hw,hq⟩ := exists_joint hf hb hi ht
  let y := A.g t
  let S := {v | p v ∈ W ∧ A.g (p v) = v}
  have hS : M.Near y (· ∈ S) := by
    have hw' : W ∈ 𝓝 (p y) := by rw [show p y = t from h₀];exact hw
    have h' := (M.eventually_point_iff y (fun v => p (M.value v) ∈ W)).mp
      (hy.continuousAt hw')
    exact h'.and (hp.mono fun _ h => (h (mem_univ _)).2)
  have hJ := (hp.self (mem_univ _)).1
  obtain ⟨U,hU,hy,h⟩ := M.exists_open_injective (q := q) hR hJ hS (by
    intro a ha b hb hab he'
    have hm : p a = p b := hq ha.1 hb.1 (by
      change (F (A.g (p a)), M.chart A.j (A.g (p a)) ∘ q) =
        (F (A.g (p b)), M.chart A.j (A.g (p b)) ∘ q)
      rw [ha.2,hb.2,he _ _ hab,he'])
    exact ha.2.symm.trans ((congrArg A.g hm).trans hb.2))
  exact ⟨q,U,hU,⟨y,hy⟩,h⟩

end ProjectiveModel
end
end ZilberPink.Coordinates
