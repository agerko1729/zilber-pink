import ZilberPink.DomainGerms

/-!
# Unquotiented parameters under a change of presentation

An identification by a constant rational matrix transfers
the holomorphic parameter test from a presentation with a
locally saturated domain and integral isometries. The
parameter can be any flag chart of the original domain.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {Γ Γ' : Subgroup (RationalChange r)}
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}
    {C : D} (L : Parameter C k) (E : Identification Γ D Γ' D')

section Topology

variable (hQ : ∀ t ∈ Γ', ∀ v u, pairing Q' (t.l.mulVec v) (t.l.mulVec u) = pairing Q' v u)
    (hd : LocallySaturated Γ' D') (hI : ∀ t ∈ Γ', t.integral)

include E hQ hd in
theorem Identification.isOpenQuotientMap :
    IsOpenQuotientMap (project (Γ := Γ) (D := D)) := by
  have he : project (Γ := Γ) (D := D) = E.homeo.symm ∘ project ∘ E.frame := by
    funext B
    change project B = E.homeo.symm (project (E.frame B))
    rw [← E.homeo_project, E.homeo.symm_apply_apply]
  refine ⟨surjective_project, E.left.continuous, ?_⟩
  rw [he]
  exact E.homeo.symm.isOpenMap.comp ((DomainQuotient.isOpenQuotientMap hQ hd).isOpenMap.comp E.frame.isOpenMap)

include E hQ hI in
theorem Identification.t2Space : T2Space (DomainQuotient Γ D) := by
  letI := PolarizedQuotient.t2Space (w := w') (a := a') Γ' hQ hI
  exact E.homeo.symm.t2Space

include E hQ hd in
theorem Parameter.covers_of_identification {U : Set (Vec k)} (hU : U ∈ 𝓝 (0 : Vec k)) :
    L.toQuotient Γ '' U ∈ 𝓝 (project (Γ := Γ) C) := by
  have ht : Tendsto (fun B : D => L.param B.val.val) (𝓝 C) (𝓝 0) := by
    rw [← L.param_center]
    exact L.analyticParam.continuousAt.tendsto.comp
      ((continuous_subtype_val.comp continuous_subtype_val).tendsto C)
  have h := (E.isOpenQuotientMap hQ hd).isOpenMap.image_mem_nhds
    ((L.eventually_recovers_class (Γ := Γ)).and (ht.eventually hU))
  exact mem_of_superset h (fun _ ⟨B, hb, he⟩ => ⟨_, hb.2, hb.1.trans he⟩)

end Topology

variable {E} {e : RationalChange r} (ha : E.ActsBy e)
    (hQ : ∀ t ∈ Γ', ∀ v u, pairing Q' (t.l.mulVec v) (t.l.mulVec u) = pairing Q' v u)
    (hd : LocallySaturated Γ' D') (hI : ∀ t ∈ Γ', t.integral)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

include ha hQ hd in
theorem Identification.ActsBy.holomorphic_at_project (A : Set (DomainQuotient Γ D))
    (C : D) (v : DomainQuotient Γ D → F) :
    Holomorphic A (project C) v ↔ ∃ f : Mat r → F, AnalyticAt ℂ f C.val.val ∧
      ∀ᶠ B in 𝓝 C, project B ∈ A → f B.val.val = v (project B) := by
  refine ⟨fun h => ?_, fun h => ⟨C, rfl, h⟩⟩
  let A' := E.homeo.symm ⁻¹' A
  have hx : E.symm.homeo (project (E.frame C)) = project C := by
    change E.homeo.symm (project (E.frame C)) = _
    rw [← E.homeo_project, E.homeo.symm_apply_apply]
  have h' : Holomorphic A' (project (E.frame C)) (v ∘ E.homeo.symm) :=
    ha.symm.pullback (fun _ h => h) hx h
  obtain ⟨f, hf, he⟩ := (DomainQuotient.holomorphic_at_project hQ hd A' _ _).mp h'
  let M := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ e.l)
  refine ⟨f ∘ M, hf.comp_of_eq (M.analyticAt _) (ha C).symm, ?_⟩
  filter_upwards [(E.frame.continuous.tendsto C).eventually he] with B hb hB
  have hy : E.homeo.symm (project (E.frame B)) = project B := by
    rw [← E.homeo_project, E.homeo.symm_apply_apply]
  change f (e.l * B.val.val) = _
  rw [← ha B]
  exact (hb (show E.homeo.symm (project (E.frame B)) ∈ A from hy.symm ▸ hB)).trans (congrArg v hy)

include ha hQ hd hI in
theorem Identification.ActsBy.holomorphic_iff_extension (A : Set (DomainQuotient Γ D))
    (x : DomainQuotient Γ D) (v : DomainQuotient Γ D → F) :
    Holomorphic A x v ↔ ∃ g, Holomorphic univ x g ∧ ∀ᶠ y in 𝓝 x, y ∈ A → g y = v y := by
  constructor
  · intro h
    let A' := E.homeo.symm ⁻¹' A
    have h' : Holomorphic A' (E.homeo x) (v ∘ E.homeo.symm) :=
      ha.symm.pullback (fun _ h => h) (E.homeo.symm_apply_apply x) h
    obtain ⟨g, hg, he⟩ := (DomainQuotient.holomorphic_iff_extension _ hQ hd A' hI _).mp h'
    refine ⟨g ∘ E.homeo, ha.pullback (fun _ _ => mem_univ _) rfl hg, ?_⟩
    filter_upwards [(E.homeo.continuous.tendsto x).eventually he] with y hy hA
    have hm : E.homeo y ∈ A' := by simpa only [A', mem_preimage, E.homeo.symm_apply_apply] using hA
    exact (hy hm).trans (congrArg v (E.homeo.symm_apply_apply y))
  · rintro ⟨g, ⟨B, rfl, f, hf, he⟩, hg⟩
    refine ⟨B, rfl, f, hf, ?_⟩
    filter_upwards [he, (E.left.continuous.tendsto B).eventually hg] with T he hg hA
    exact (he (mem_univ _)).trans (hg hA)

include ha hQ hd in
theorem Parameter.holomorphic_univ_iff_of_identification (v : DomainQuotient Γ D → F) :
    Holomorphic univ (project C) v ↔ AnalyticAt ℂ (v ∘ L.toQuotient Γ) 0 := by
  rw [ha.holomorphic_at_project hQ hd]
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

include ha hQ hd hI in
/-- Test relative holomorphicity in any flag parameter of the
original presentation, including above a ramified point. -/
theorem Parameter.holomorphic_iff_parameter_of_identification
    (A : Set (DomainQuotient Γ D)) (v : DomainQuotient Γ D → F) :
    Holomorphic A (project C) v ↔ ∃ g : DomainQuotient Γ D → F,
      AnalyticAt ℂ (g ∘ L.toQuotient Γ) 0 ∧ ∀ᶠ y in 𝓝 (project C), y ∈ A → g y = v y := by
  rw [ha.holomorphic_iff_extension hQ hd hI]
  simp only [L.holomorphic_univ_iff_of_identification ha hQ hd]

end ZilberPink.Coordinates.DomainQuotient
