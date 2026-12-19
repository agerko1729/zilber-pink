import ZilberPink.ABZAction
import ZilberPink.ArithmeticClosure
import ZilberPink.ADCCountable
import ZilberPink.SmoothSpecial
import ZilberPink.SmoothOrbit
import ZilberPink.PeriodGeometry

/-!
# Arithmetic descent of special subvarieties from pointwise orbit dimensions
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)

theorem domain_action_eq (s : X ≃ₜ X) (he : ∀ x, V.pointOrbitRank (s x) = V.pointOrbitRank x)
    (Y : Subvariety X) : V.data.a (subvarietyAction s Y) = V.data.a Y := by
  have h := V.domain_isGreatest (subvarietyAction s Y)
  change IsGreatest (V.pointOrbitRank '' s '' (Y : Set X)) _ at h
  rw [← image_comp,show V.pointOrbitRank ∘ s = V.pointOrbitRank from funext he] at h
  exact h.unique (V.domain_isGreatest Y)

include hs in
theorem special_of_rank_preserving (s : X ≃ₜ X) (he : ∀ x, V.pointOrbitRank (s x) = V.pointOrbitRank x)
    {Y : Subvariety X} (hY : Y ∈ V.data.special) : subvarietyAction s Y ∈ V.data.special := by
  intro Z hlt hg
  obtain ⟨W,rfl⟩ := (subvarietyAction s).surjective Z
  have hk := V.domain_eq_smooth hs hlt.le hg.symm
  rw [V.domain_action_eq s he Y,V.domain_action_eq s he W] at hk
  exact (V.domain_lt_of_special_smooth hs hY ((subvarietyAction s).lt_iff_lt.mp hlt)).ne hk

variable (hM : M.StableOverAlgebraics)
    (h : ∀ (σ : ArithmeticAut) x, V.pointOrbitRank (hM.act σ x) = V.pointOrbitRank x)
include hs h

theorem special_defined_of_rank_invariant {Y : Subvariety X} (hY : Y ∈ V.data.special) :
    Chow.DefinedOverAlgebraics M.chow (Y : Set X) := by
  obtain ⟨z,_⟩ := Y.isIrreducible.1
  obtain ⟨Γ,hΓ,hl⟩ := V.exists_arithmeticLevel hs z
  have hc := V.countable_special_smooth hs (V.domainGeometry hs hΓ hl.domain).1
  apply hM.definedOverAlgebraics_of_countable_orbit Y.isClosed
  apply (hc.image (fun T => (T : Set X))).mono
  rintro _ ⟨σ,rfl⟩
  exact ⟨subvarietyAction (hM.act σ) Y,V.special_of_rank_preserving hs _ (h σ) hY,rfl⟩

theorem optimum_defined_of_rank_invariant {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A)
    {Y : Subvariety X} (hY : Y ∈ optima V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics M.chow (Y : Set X) := by
  obtain ⟨Z,hZ,_,hm⟩ := V.optimum_component_smooth hs hY
  have hz := V.special_defined_of_rank_invariant hs hM h hZ
  have ha : IsClosed A := by
    rw [← Subset.antisymm (M.arithmeticClosure_minimal hA Subset.rfl) (M.subset_arithmeticClosure A)]
    exact M.arithmeticClosure_closed A
  refine hM.component_defined (ha.inter Z.isClosed) ?_ hm
  apply (hM.definedOverAlgebraics_iff_invariant (ha.inter Z.isClosed)).mpr
  intro σ
  rw [image_inter (hM.act σ).injective,hM.image_eq_of_definedOverAlgebraics hA,
    hM.image_eq_of_definedOverAlgebraics hz]

end ZilberPink.Coordinates.Variation
