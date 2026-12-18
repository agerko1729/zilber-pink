import ZilberPink.DomainParameter

/-!
# Holomorphic functions in domain coordinates

In a regular domain chart, functions on the quotient are
holomorphic precisely when they pull back to holomorphic germs
in the chart before taking the stabilizer quotient. Invariance
is automatic since the functions are on the quotient.
-/

namespace ZilberPink.Coordinates.DomainQuotient.Parameter

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {C : D} (L : Parameter C k)

theorem param_center : L.param C.val.val = 0 := by
  simpa only [L.center] using L.inverse.self_of_nhds

theorem continuousAt_lift : ContinuousAt L.lift 0 :=
  tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr L.analytic.continuousAt)

def toQuotient (Γ : Subgroup (RationalChange r)) : Vec k → DomainQuotient Γ D :=
  project ∘ L.lift

theorem eventually_recovers_class :
    ∀ᶠ B in 𝓝 C, L.toQuotient Γ (L.param B.val.val) = project B := by
  filter_upwards [L.recovers] with B hB
  apply Subtype.ext
  exact (PolarizedQuotient.mk_eq_iff Γ _ _).mpr ⟨1, Γ.one_mem,
    fun p => (hB p).symm.trans (PolarizedQuotient.one_step_image _ _ _).symm⟩

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hd : LocallySaturated Γ D)

include hQ hd in
/-- The chart reaches a whole neighborhood of the class. -/
theorem covers {U : Set (Vec k)} (hU : U ∈ 𝓝 (0 : Vec k)) :
    L.toQuotient Γ '' U ∈ 𝓝 (project (Γ := Γ) C) := by
  have ht : Tendsto (fun B : D => L.param B.val.val) (𝓝 C) (𝓝 0) := by
    rw [← L.param_center]
    exact L.analyticParam.continuousAt.tendsto.comp
      ((continuous_subtype_val.comp continuous_subtype_val).tendsto C)
  have h := (isOpenQuotientMap hQ hd).isOpenMap.image_mem_nhds
    ((L.eventually_recovers_class (Γ := Γ)).and (ht.eventually hU))
  exact mem_of_superset h (fun _ ⟨B, hb, he⟩ => ⟨_, hb.2, hb.1.trans he⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

include hQ hd in
theorem holomorphic_univ_iff (v : DomainQuotient Γ D → E) :
    Holomorphic univ (project C) v ↔ AnalyticAt ℂ (v ∘ L.toQuotient Γ) 0 := by
  rw [holomorphic_at_project hQ hd]
  constructor
  · rintro ⟨f, hf, he⟩
    have hc : (L.lift 0).val.val = C.val.val := by rw [L.center]
    apply (hf.comp_of_eq L.analytic hc).congr
    have ht : Tendsto L.lift (𝓝 0) (𝓝 C) := by
      simpa only [L.center] using L.continuousAt_lift.tendsto
    exact (ht.eventually he).mono fun _ h => h (mem_univ _)
  · intro hv
    refine ⟨(v ∘ L.toQuotient Γ) ∘ L.param, hv.comp_of_eq L.analyticParam L.param_center, ?_⟩
    exact L.eventually_recovers_class.mono fun _ he _ => congrArg v he

include hQ hd in
/-- Extension from a relative germ to a function on the quotient
which is analytic in the unquotiented flag parameter. -/
theorem holomorphic_iff_parameter (hI : ∀ e ∈ Γ, e.integral)
    (A : Set (DomainQuotient Γ D)) (v : DomainQuotient Γ D → E) :
    Holomorphic A (project C) v ↔ ∃ g : DomainQuotient Γ D → E,
      AnalyticAt ℂ (g ∘ L.toQuotient Γ) 0 ∧ ∀ᶠ y in 𝓝 (project C), y ∈ A → g y = v y := by
  rw [holomorphic_iff_extension (project C) hQ hd A hI v]
  simp only [L.holomorphic_univ_iff hQ hd]

end ZilberPink.Coordinates.DomainQuotient.Parameter
