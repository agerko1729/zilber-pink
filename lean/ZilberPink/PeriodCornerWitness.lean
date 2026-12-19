import ZilberPink.PeriodCornerBranch
import ZilberPink.LiftBranchWitness
import ZilberPink.PeriodCornerIrregular

/-!
# A second chart detecting singularity through a limiting period
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

open ProjectiveModel.TorusChart

variable [Nonempty (DomainQuotient Γ (V.hodgeDomain z))]
    (J : Finset M.TorusChart) (hJ : ∀ x, ∃ P ∈ J, x ∈ P.seen)
include hJ

theorem badPair_of_irregular {f : Vec d → X} {u : Vec d}
    (ha : BranchAnalytic (V.chartPeriod hs hΓ ∘ f) u)
    (hp : BranchFull (V.data.p (whole X)).toNat (V.chartPeriod hs hΓ ∘ f) u)
    (hb : V.chosenPeriodMap hΓ (f u) ∈ V.hodgeSingular hΓ) :
    ∃ P ∈ J, ∃ t ∈ core (V.chartPeriod hs hΓ) P, value (V.chartPeriod hs hΓ) P t = V.chartPeriod hs hΓ (f u) ∧
      BadPair (V.data.p (whole X)).toNat (V.chartPeriod hs hΓ ∘ f) u (value (V.chartPeriod hs hΓ) P) t := by
  letI := V.t2Space_domain hs hΓ hl
  let q := V.chartPeriod hs hΓ
  let Z := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
  have hZ : values J q = Z := (values_eq J q
    (fun P _ t ht => V.chartPeriod_continuous hs hΓ (P.source t ht))
    (fun P _ => V.chartPeriod_cluster hs hΓ hl P) hJ).trans (congrArg closure (V.range_chartPeriod hs hΓ))
  have hv (v : Vec d) : q (f v) ∈ Z := subset_closure ((V.range_chartPeriod hs hΓ) ▸ mem_range_self (f v))
  let W := fun e (g : Vec e → DomainQuotient Γ (V.hodgeDomain z)) (y : Vec e) =>
    ∃ P ∈ J, ∃ t ∈ core q P, e = P.d ∧ HEq g (value q P) ∧ HEq y t
  have hW (e g y) (h : W e g y) : ContinuousAt g y := by
    obtain ⟨P,hP,t,ht,rfl,hg,hy⟩ := h
    rw [eq_of_heq hg,eq_of_heq hy]
    exact (V.analytic_limit_chart hs hΓ hl P ht.2).1
  have hc (T : Set (DomainQuotient Γ (V.hodgeDomain z)))
      (hh : ∀ e g y, W e g y → g y = q (f u) → g ⁻¹' T ∈ 𝓝 y) : T ∈ 𝓝[Z] (q (f u)) := by
    rw [← hZ]
    refine near_values J q (fun P _ => V.chartPeriod_cluster hs hΓ hl P) ?_
    exact fun P hP t ht he => hh _ _ _ ⟨P,hP,t,ht,rfl,HEq.rfl,HEq.rfl⟩ he
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (q (f u))
  obtain ⟨R⟩ := V.embedded_periodClosure hs hΓ hl L
  have hi := (V.irregular_iff_singular hs hΓ hl _).mpr hb
  obtain ⟨e,g,y,⟨P,hP,t,ht,hd,hg,hy⟩,he,hh⟩ :=
    exists_badPair L L.mem ha.1 (ha.2 _ L.mem) (hp _ L.mem) (Eventually.of_forall hv)
      (R.zerosAt ⟨_,⟨hv u,L.mem⟩,rfl⟩) hi W hW hc
  subst e
  rw [eq_of_heq hg,eq_of_heq hy] at he hh
  exact ⟨P,hP,t,ht,he,hh⟩
end
end ZilberPink.Coordinates.Variation
