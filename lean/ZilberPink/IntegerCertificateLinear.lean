import ZilberPink.ACDModel
import ZilberPink.CoefficientMotionRank

/-!
# Factoring a linear response modulo the image of a correction operator
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace LinearCertificate

variable {E F G T : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] [AddCommGroup T] [Module ℂ T]

private theorem factor (A : E →ₗ[ℂ] F) (B : E →ₗ[ℂ] G) (h : ∀ x, A x = 0 → B x = 0) :
    ∃ L : F →ₗ[ℂ] G, ∀ x, L (A x) = B x := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := (B.comp g).exists_extend
  refine ⟨L,fun x => (LinearMap.congr_fun hL (A.rangeRestrict x)).trans ?_⟩
  have he : A (g (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x))
  have hz := h (g (A.rangeRestrict x) - x) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hz
  exact hz

theorem factor_modulo (A : E →ₗ[ℂ] F) (B : E →ₗ[ℂ] G) (D : T →ₗ[ℂ] G)
    (h : A.ker.map B ≤ D.range) : ∃ (U : E →ₗ[ℂ] T) (V : F →ₗ[ℂ] G), D.comp U + V.comp A = B := by
  let b := (B.comp A.ker.subtype).codRestrict D.range fun x => h ⟨x.val,x.property,rfl⟩
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨U,hU⟩ := (s.comp b).exists_extend
  have hv (x : E) (hx : A x = 0) : (B-D.comp U) x = 0 := by
    let t : A.ker := ⟨x,hx⟩
    have he : U x = s (b t) := LinearMap.congr_fun hU t
    have hh : D (s (b t)) = B x := congrArg Subtype.val (LinearMap.congr_fun hs (b t))
    change B x - D (U x) = 0
    rw [he,hh,sub_self]
  obtain ⟨V,hV⟩ := factor A (B-D.comp U) hv
  refine ⟨U,V,LinearMap.ext fun x => ?_⟩
  change D (U x) + V (A x) = B x
  rw [hV,LinearMap.sub_apply,LinearMap.comp_apply,add_sub_cancel]

end LinearCertificate
end
end ZilberPink.Coordinates
