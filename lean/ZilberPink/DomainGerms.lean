import ZilberPink.DomainIdentification

/-!
# Holomorphic germs under a rational change of reference lattice

When the frame identification is a constant rational change of
marking, the homeomorphism on the domain quotients preserves
relative holomorphic germs and regularity in every dimension.
-/

namespace ZilberPink.Coordinates.DomainQuotient.Identification

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {Γ Γ' : Subgroup (RationalChange r)}
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}
    (E : Identification Γ D Γ' D') (e : RationalChange r)

def ActsBy : Prop := ∀ B, (E.frame B).val.val = e.l * B.val.val

variable {E e}

theorem ActsBy.symm (h : E.ActsBy e) : E.symm.ActsBy e⁻¹ := by
  intro C
  change (E.frame.symm C).val.val = e.v * C.val.val
  have he := h (E.frame.symm C)
  rw [E.frame.apply_symm_apply] at he
  rw [he, ← mul_assoc, e.vl, one_mul]

variable {A : Set (DomainQuotient Γ D)} {A' : Set (DomainQuotient Γ' D')}
    {x : DomainQuotient Γ D} {x' : DomainQuotient Γ' D'} {k : ℕ}

theorem ActsBy.pullback (h : E.ActsBy e) (ha : MapsTo E.homeo A A') (hx : E.homeo x = x')
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : DomainQuotient Γ' D' → F}
    (hv : Holomorphic A' x' v) : Holomorphic A x (v ∘ E.homeo) := by
  obtain ⟨C, hc, f, hf, he⟩ := hv
  obtain ⟨B, rfl⟩ := E.frame.surjective C
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ e.l)
  refine ⟨B, E.homeo.injective ((E.homeo_project B).trans (hc.trans hx.symm)), f ∘ L,
    hf.comp_of_eq (L.analyticAt _) (h B).symm, ?_⟩
  filter_upwards [(E.frame.continuous.tendsto B).eventually he] with T ht hT
  change f (e.l * T.val.val) = v (E.homeo (project T))
  rw [← h T, E.homeo_project]
  exact ht (E.homeo_project T ▸ ha hT)

theorem ActsBy.regular_of (h : E.ActsBy e) (ha : MapsTo E.homeo A A')
    (hb : MapsTo E.homeo.symm A' A) (hx : E.homeo x = x') (hr : Regular A' x' k) :
    Regular A x k := by
  have hx' : E.symm.homeo x' = x := hx ▸ E.homeo.symm_apply_apply x
  obtain ⟨f, g, hf, hg, hf₀, hg₀, hi, hj, hh⟩ := hr
  refine ⟨f ∘ E.homeo, E.homeo.symm ∘ g, h.pullback ha hx hf, E.homeo.symm.continuous.continuousAt.comp hg,
    (congrArg f hx).trans hf₀, (congrArg E.homeo.symm hg₀).trans hx', ?_, ?_, ?_⟩
  · filter_upwards [hi] with t ht
    refine ⟨hb ht.1, ?_⟩
    simpa only [Function.comp_apply, E.homeo.apply_symm_apply] using ht.2
  · rw [← hx] at hj
    filter_upwards [(E.homeo.continuous.tendsto x).eventually hj] with y hy hm
    simp only [Function.comp_apply, hy (ha hm), E.homeo.symm_apply_apply]
  · exact fun v hv => hh (v ∘ E.homeo.symm) (h.symm.pullback hb hx' hv)

theorem ActsBy.regular_iff (h : E.ActsBy e) (he : E.homeo '' A = A') (hx : E.homeo x = x') :
    Regular A x k ↔ Regular A' x' k := by
  have ha : MapsTo E.homeo A A' := image_subset_iff.mp he.le
  have hb : MapsTo E.homeo.symm A' A := by
    rw [← he]
    rintro _ ⟨y, hy, rfl⟩
    rwa [E.homeo.symm_apply_apply]
  have hx' : E.symm.homeo x' = x := hx ▸ E.homeo.symm_apply_apply x
  exact ⟨h.symm.regular_of hb ha hx', h.regular_of ha hb hx⟩

end ZilberPink.Coordinates.DomainQuotient.Identification
