import ZilberPink.ACBDomain
import ZilberPink.ExtensionGeometryFrame
import ZilberPink.DomainCoordinates

/-!
# Convergence in the original period domain

Convergence of the projections onto Hodge summands, in a
marking obtained by transport, yields convergence of flag
classes at any domain level.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedLine DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    {I : Type} {l : Filter I} [l.NeBot] {f : I → X} {H : I → Mat r}

include hl in
theorem period_limit_of_parts {B : Mat r} (hB : Polarized V.weight V.label (V.Q z) B)
    (ht : Tendsto (fun t => parts V.label (H t)) l (𝓝 (parts V.label B)))
    (hp : ∀ᶠ t in l, ∃ γ : Path (M.point (f t)) (M.point z), (V.transportedFrame γ).val = H t) :
    ∃ C : V.hodgeDomain z, C.val.val = B ∧ Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) l (𝓝 (project C)) := by
  classical
  let T := fun P => align V.label P (parts V.label B)
  have hT : Continuous T := (continuous_align V.label).comp (continuous_id.prodMk continuous_const)
  have h₀ : T (parts V.label B) = 1 := (splits_parts hB).align_self
  have hd : (T (parts V.label B)).det ≠ 0 := by simp [h₀]
  let G := fun t => T (parts V.label (H t)) * B
  have hg : Tendsto G l (𝓝 B) := by
    simpa only [h₀,one_mul,Function.comp_def] using
      ((hT.tendsto (parts V.label B)).comp ht).mul (tendsto_const_nhds (x := B))
  have he : ∀ᶠ t in l, ∃ C : V.hodgeDomain z, C.val.val = G t ∧ project C = V.hodgePeriodMap hΓ hs (M.point (f t)) := by
    filter_upwards [hp,ht.eventually (hT.matrix_det.continuousAt.eventually_ne hd)] with t hγ hdet
    obtain ⟨γ,he⟩ := hγ
    have hH : Polarized V.weight V.label (V.Q z) (H t) := he ▸ V.polarized_transportedFrame γ
    have hG : (G t).det ≠ 0 := by
      rw [show G t = T (parts V.label (H t)) * B from rfl,Matrix.det_mul]
      exact mul_ne_zero hdet hB.basis
    have heq : parts V.label (G t) = parts V.label (H t) := (splits_parts hH).parts_align hB hdet
    have hflags := steps_eq_of_parts hG hH.basis heq
    rw [← he] at hflags
    obtain ⟨D,hD,hDC⟩ := V.hodgeDomain_flagInvariant z _ ⟨_,V.transportedFrame_mem_hodgeDomain hs γ,rfl⟩ (G t) hG hflags
    exact ⟨⟨D,hD⟩,hDC,V.project_hodgeDomain_eq_of_step hs hΓ γ _ (fun p => (congrArg (fun A => step V.label A p) hDC).trans (hflags p))⟩
  have hc : IsClosed (V.hodgeDomain z) := (V.rational_genericGroup hs z).isClosed_genericDomain
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  have hmem : ⟨B,hB.mem_polarizedFrames⟩ ∈ V.hodgeDomain z := by
    obtain ⟨S,hS,hS'⟩ := isClosed_induced_iff.mp hc
    rw [← hS']
    apply hS.mem_of_tendsto hg
    filter_upwards [he] with t ht
    obtain ⟨D,hD,_⟩ := ht
    rw [← hD]
    exact (show D.val ∈ Subtype.val ⁻¹' S by rw [hS']; exact D.property)
  let C : V.hodgeDomain z := ⟨⟨B,hB.mem_polarizedFrames⟩,hmem⟩
  let F := fun t => if h : ∃ D : V.hodgeDomain z, D.val.val = G t then h.choose else C
  have hF : ∀ᶠ t in l, (F t).val.val = G t ∧ project (F t) = V.hodgePeriodMap hΓ hs (M.point (f t)) := by
    filter_upwards [he] with t ht
    obtain ⟨D,hD,hp⟩ := ht
    have h : ∃ D : V.hodgeDomain z, D.val.val = G t := ⟨D,hD⟩
    have hh : F t = D := (dif_pos h).trans (Subtype.ext (Subtype.ext (h.choose_spec.trans hD.symm)))
    rw [hh]
    exact ⟨hD,hp⟩
  have hFt : Tendsto F l (𝓝 C) := tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (hg.congr' (hF.mono fun _ h => h.1.symm)))
  exact ⟨C,rfl,((V.isOpenQuotientMap_domain hs hΓ hl).continuous.tendsto C |>.comp hFt).congr' (hF.mono fun _ h => h.2)⟩

end ZilberPink.Coordinates.Variation
