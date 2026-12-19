import ZilberPink.LocalBranchExtend
import ZilberPink.GermAnalytic
import ZilberPink.LocalPeriodBound

/-! # Minor orders and local graphs on a smooth model -/

namespace ZilberPink.Coordinates.ProjectiveModel

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d k m l j : ℕ} (M : ProjectiveModel X n)

def ThickAt (k m : ℕ) (F : X → Vec l) (x : X) : Prop :=
  ∀ (e : ℕ) (g : Vec e → X), g 0 = x → M.Plot g → Thick k m (F ∘ g) 0

def GraphAt (k : ℕ) (F : X → Vec l) (x : X) : Prop :=
  ∃ (q : Vec l → Vec k) (ψ : Vec k → Vec l), AnalyticAt ℂ q (F x) ∧ AnalyticAt ℂ ψ (q (F x)) ∧
    M.Near x (fun y => F y = ψ (q (F y)))

variable {M} {F : X → Vec l} {x : X} (A : M.LocalPlot univ x d)

theorem LocalPlot.thick_iff (hF : M.GermAnalytic F x) : M.ThickAt k m F x ↔ Thick k m (F ∘ A.g) 0 := by
  refine ⟨fun h => h _ _ A.center A.plot,fun h e g hg ha => ?_⟩
  let T := fun t => A.q (M.chart A.j (g t))
  have ht : T 0 = 0 := by rw [show T 0 = A.q (M.chart A.j (g 0)) from rfl,hg,A.origin]
  have hT : AnalyticAt ℂ T 0 := A.analytic.comp_of_eq
    (ha.analytic_chart (hg.symm ▸ (A.recovers.self (mem_univ _)).1)) (congrArg _ hg)
  have hB : AnalyticAt ℂ (F ∘ A.g) (T 0) := by rw [ht]; exact (A.center.symm ▸ hF).plot A.plot
  have h' : Thick k m (F ∘ A.g) (T 0) := by rwa [ht]
  refine (h'.pre hB hT).congr ?_
  subst x
  filter_upwards [ha.eventually_of_near A.recovers] with t ht
  exact congrArg F (ht (mem_univ _)).2

theorem LocalPlot.graph_iff : M.GraphAt k F x ↔ Graph k (F ∘ A.g) 0 := by
  simp only [GraphAt,Graph,FactorsAt,comp_apply,A.center]
  constructor
  · rintro ⟨q,ψ,hq,hψ,he⟩
    rw [← A.center] at he
    have he' := A.plot.eventually_of_near he
    exact ⟨q,hq,ψ,hψ,he'⟩
  rintro ⟨q,hq,ψ,hψ,he⟩
  exact ⟨q,ψ,hq,hψ,A.near_of_eventually he⟩

theorem ThickAt.post {G : X → Vec j} {q : Vec l → Vec j} (h : M.ThickAt k m F x)
    (hF : M.GermAnalytic F x) (hq : AnalyticAt ℂ q (F x)) (he : M.Near x (fun y => q (F y) = G y)) :
    M.ThickAt k m G x := by
  rintro e g rfl hg
  exact ((h e g rfl hg).post hq (hF.plot hg)).congr (hg.eventually_of_near he)

theorem GraphAt.post {G : X → Vec j} {q : Vec l → Vec j} {p : Vec j → Vec l} (h : M.GraphAt k F x)
    (hq : AnalyticAt ℂ q (F x)) (hp : AnalyticAt ℂ p (G x))
    (he : M.Near x (fun y => q (F y) = G y ∧ p (G y) = F y)) : M.GraphAt k G x := by
  obtain ⟨a,ψ,ha,hψ,hh⟩ := h
  refine ⟨a ∘ p,q ∘ ψ,ha.comp_of_eq hp he.self.2,?_,(he.and hh).mono fun y hy => ?_⟩
  · rw [comp_apply,he.self.2]
    exact hq.comp_of_eq hψ hh.self.symm
  simp only [comp_apply,hy.1.2,← hy.2,hy.1.1]

theorem GraphAt.near (h : M.GraphAt k F x) (hF : M.GermAnalytic F x) : M.Near x (M.GraphAt k F) := by
  obtain ⟨q,ψ,hq,hψ,he⟩ := h
  have hp := hF.continuousAt.eventually (hq.eventually_analyticAt.and (hq.continuousAt.eventually hψ.eventually_analyticAt))
  exact (((M.eventually_point_iff _ _).mp hp).and he.near).mono fun _ h => ⟨q,ψ,h.1.1,h.1.2,h.2⟩

end ZilberPink.Coordinates.ProjectiveModel
