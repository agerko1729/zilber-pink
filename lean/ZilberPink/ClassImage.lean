import ZilberPink.AnalyticTransport
import ZilberPink.BoundedPaths
import ZilberPink.SheetDescent

/-!
# Analytic images of invariant selections of bounded classes

The integral class condition is analytic in a flat marking.
A selection invariant under class steps is locally tested by
finitely many such conditions, also on a noncompact base.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r K : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem analytic_class_image (hw : V.weight = 0) (S : Set (V.BoundedClass K))
    (hs : ∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S) :
    M.PlotAnalyticSet (BoundedClass.x '' S) := by
  classical
  intro d f hf
  let i := f 0
  have hi := V.covers i
  obtain ⟨T, hT⟩ := V.finite_classes_on_plot hw K hf hi
  let A := T.filter fun v => ∃ p ∈ S, p.chart = i ∧ p.v = v
  have he (v : ↥A) : ∃ p ∈ S, p.chart = i ∧ p.v = v.val :=
    (Finset.mem_filter.mp v.property).2
  choose a ha hai hav using he
  have hInt (v : ↥A) : Tensor.IntegralVec v.val := (hav v) ▸ (a v).integral
  choose g hg heq using fun v => V.hodge_equations_on_plot hw (hInt v).real hf hi
  obtain ⟨F, haF, hF⟩ := finite_union_equations (fun v j t => g v t j)
    (fun v j => analyticAt_pi_iff.mp (hg v) j)
  refine ⟨F, haF, ?_⟩
  filter_upwards [hT, eventually_all.mpr heq, hf.eventually_of_near (V.openPatch i i hi)] with t ht he hp
  rw [← hF t]
  constructor
  · rintro ⟨p, hpS, hpx⟩
    obtain ⟨q, hqx, hqi, hq⟩ := p.exists_rechart (hpx.symm ▸ hp)
    have hqv : q.v ∈ A := Finset.mem_filter.mpr
      ⟨ht q (hqx.trans hpx) hqi, q, hs p q hq hpS, hqi, rfl⟩
    let v : ↥A := ⟨q.v, hqv⟩
    have hh : v.val ∈ piece V.label (V.H i (f t)) 0 := by
      rw [← hqi, ← hpx, ← hqx]
      exact q.hodge
    exact ⟨v, fun j => congrFun ((he v).mp hh) j⟩
  · rintro ⟨v, hv⟩
    have hb := (a v).bound
    rw [hai, hav] at hb
    let p : V.BoundedClass K := ⟨f t, i, hp, v.val, hInt v, (he v).mpr (funext hv), hb⟩
    exact ⟨p, hs (a v) p (Or.inl ⟨hai v, hav v⟩) (ha v), rfl⟩

end ZilberPink.Coordinates.Variation
