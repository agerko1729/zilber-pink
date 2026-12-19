import ZilberPink.YFBounded
import ZilberPink.ABGOrbit
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Short words over a local ring

Reduce the image algebra itself to the residue field.
Its reduction can have larger rank than the span obtained
by first reducing the ambient matrices. Nakayama lifts
the spanning property to the original image algebra.
-/

namespace ZilberPink.Trace.ShortWords

open Set Module
open scoped TensorProduct

variable {R G A : Type} [CommRing R] [IsLocalRing R] [Monoid G] [Ring A]
    [Algebra R A] [Module.Free R A] [Module.Finite R A]

theorem span_tests (ρ : G →* A) {S : Set G} (hg : Submonoid.closure S = ⊤)
    (he : Submodule.span R (range ρ) = ⊤) :
    Submodule.span R (ρ '' Energy.tests S (finrank R A)) = ⊤ := by
  let k := IsLocalRing.ResidueField R
  let j : A →ₐ[R] k ⊗[R] A := Algebra.TensorProduct.includeRight
  let τ := j.toRingHom.toMonoidHom.comp ρ
  have hd : finrank k (k ⊗[R] A) = finrank R A := Module.finrank_baseChange
  have h (T : Set A) : Submodule.span R T = ⊤ ↔ Submodule.span k (j '' T) = ⊤ := by
    rw [← IsLocalRing.map_tensorProduct_mk_eq_top,Submodule.map_span,
      ← Submodule.restrictScalars_span R k Ideal.Quotient.mk_surjective,
      Submodule.restrictScalars_eq_top_iff]
    rfl
  apply (h _).mpr
  apply top_unique
  rw [← (h _).mp he]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  have hb := Energy.mem_wordSpan_finrank k τ S hg g
  rw [hd] at hb
  refine Submodule.span_mono ?_ hb
  rintro _ ⟨w,hw,hl,rfl⟩
  exact ⟨ρ w.prod,⟨w.prod,⟨w,hw,hl,rfl⟩,rfl⟩,rfl⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem mem_span_tests (ρ : G →* A) {S : Set G} (hg : Submonoid.closure S = ⊤) (g : G) :
    ρ g ∈ Submodule.span R (ρ '' Energy.tests S (finrank R A)) := by
  let B := Algebra.adjoin R (MonoidHom.mrange ρ : Set A)
  have hB : B.toSubmodule = Submodule.span R (range ρ) := by
    rw [show B = Algebra.adjoin R (MonoidHom.mrange ρ : Set A) from rfl,
      Algebra.adjoin_eq_span,(MonoidHom.mrange ρ).closure_eq]
    rfl
  letI : Module.Free R B := Module.Free.of_basis (Submodule.basisOfPid (finBasis R A) B.toSubmodule).2
  letI : Module.Finite R B := inferInstanceAs (Module.Finite R B.toSubmodule)
  have hρ (z) : ρ z ∈ B := Algebra.subset_adjoin ⟨z,rfl⟩
  let τ : G →* B := ρ.codRestrict B hρ
  have hs : Submodule.span R (range τ) = ⊤ := (B.toSubmodule.span_range_subtype_eq_top_iff hρ).mpr hB.symm
  have hm : τ g ∈ Submodule.span R (τ '' Energy.tests S (finrank R B)) := by
    rw [span_tests τ hg hs]
    exact Submodule.mem_top
  have hd : finrank R B ≤ finrank R A := LinearMap.finrank_le_finrank_of_injective B.toSubmodule.subtype_injective
  have hh : Submodule.span R (τ '' Energy.tests S (finrank R B)) ≤
      (Submodule.span R (ρ '' Energy.tests S (finrank R A))).comap B.toSubmodule.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,hw,hl,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨w.prod,⟨w,hw,hl.trans hd,rfl⟩,rfl⟩
  exact hh hm

end ZilberPink.Trace.ShortWords
