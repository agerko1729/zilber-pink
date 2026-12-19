import ZilberPink.BranchList

/-! # Jacobian orders in a quotient measured by mixed moments of translated flags -/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set BranchFrame ComplexGerms.LocalBranch
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r k l c : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q} {D : Set (polarizedFrames w a Q)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hD : DomainQuotient.LocallySaturated Γ D)
    {b : Vec l → DomainQuotient Γ D} {H : Vec l → Mat r}
    (J : Fin c ≃ flagStabilizer Γ C)

include hQ hI hD in
theorem orbitList_factors (L : DomainQuotient.EmbeddingChart (b 0) k) (hc : mk Γ C = (b 0).val)
    (hH : AnalyticAt ℂ H 0) (h₀ : H 0 = C.val)
    (he : ∀ᶠ t in 𝓝 0, ∃ T, T.val = H t ∧ mk Γ T = (b t).val) :
    ∃ g : Vec (count r c) → Vec k, AnalyticAt ℂ g (orbitList J (H 0)) ∧
      ∀ᶠ t in 𝓝 0, g (orbitList J (H t)) = L.coord (b t) := by
  classical
  let v := fun z => if h : z ∈ mk Γ '' D then L.coord ⟨z,h⟩ else 0
  have heq (z : DomainQuotient Γ D) : v z.val = L.coord z := dif_pos z.property
  have hv : DomainQuotient.Holomorphic univ (b 0) (v ∘ Subtype.val) := by
    rw [show v ∘ Subtype.val = L.coord from funext heq]
    exact L.holomorphic _ L.mem
  have hv' := (DomainQuotient.holomorphic_iff hQ hD v).mp hv
  rw [← hc] at hv'
  obtain ⟨f,hf,hh⟩ := (frameHolomorphic_iff hQ C).mp hv'
  rw [nhds_subtype] at hh
  obtain ⟨U,hU,hu⟩ := mem_comap.mp hh
  obtain ⟨R,hR⟩ := exists_representatives_normalize C hQ hI
  have hr := R.isOpen.mem_nhds R.mem
  rw [nhds_subtype] at hr
  obtain ⟨W,hW,hw⟩ := mem_comap.mp hr
  let A := fun i t => normalize a C.val (J i).val.l (H t)
  have ha (i) : AnalyticAt ℂ (A i) 0 :=
    analytic_normalize a analyticAt_const analyticAt_const hH C.property.1 (J i).val.det_left_ne_zero h₀
  have hd (i) : C.val * A i 0 = C.val := by unfold A;rw [h₀,normalize_self a C.property.1 (J i).val.det_left_ne_zero,mul_one]
  let F := fun T => f (C.val * T)
  have hF (i) : AnalyticAt ℂ F (A i 0) := hf.comp_of_eq (HodgeMinors.Relative.analytic_mul analyticAt_const analyticAt_id) (hd i)
  have hval (i) : F ∘ A i =ᶠ[𝓝 0] L.coord ∘ b := by
    have ht : Tendsto (fun t => C.val * A i t) (𝓝 0) (𝓝 C.val) :=
      by
        have h : ContinuousAt (fun t => C.val * A i t) 0 :=
          (HodgeMinors.Relative.analytic_mul analyticAt_const (ha i)).continuousAt
        simpa only [hd] using h.tendsto
    have hH' : Tendsto H (𝓝 0) (𝓝 C.val) := h₀ ▸ hH.continuousAt.tendsto
    filter_upwards [ht.eventually hU,hH'.eventually hW,he] with t ht ht' he
    obtain ⟨T,h₁,h₂⟩ := he
    obtain ⟨S,hS,hS'⟩ := R.same (J i) T (hw (a := T) (show T.val ∈ W by rw [h₁];exact ht'))
    have he' : S.val = C.val * A i t := by rw [hS,hR,h₁]
    have he'' := hS'.trans h₂
    have h := hu (a := S) (show S.val ∈ U by rw [he'];exact ht) ⟨b t,mem_univ _,he''.symm⟩
    change f (C.val * A i t) = L.coord (b t)
    rw [← he',h,he'',heq]
  exact factors_moments (J.symm 1) (fun i => (ha i).continuousAt) (hF _) hval

include hQ hI hD in
theorem thick_orbitList_iff (L : DomainQuotient.EmbeddingChart (b 0) k) (hc : mk Γ C = (b 0).val)
    (hb : ContinuousAt b 0) (hH : AnalyticAt ℂ H 0) (h₀ : H 0 = C.val)
    (he : ∀ᶠ t in 𝓝 0, ∃ T, T.val = H t ∧ mk Γ T = (b t).val) (p m : ℕ) :
    Thick p m (L.coord ∘ b) 0 ↔ Thick p m (orbitList J ∘ H) 0 := by
  obtain ⟨g,hg,he'⟩ := factor_orbitList hQ hI hD J L hc hb hH h₀ he
  obtain ⟨f,hf,he''⟩ := orbitList_factors hQ hI hD J L hc hH h₀ he
  have ht := (analytic_orbitList J).comp_of_eq hH h₀
  have hu : AnalyticAt ℂ (L.coord ∘ b) 0 := (hf.comp_of_eq ht rfl).congr he''
  exact ⟨fun h => (h.post hg hu).congr he',fun h => (h.post hf ht).congr he''⟩

end
end ZilberPink.Coordinates.PolarizedQuotient
