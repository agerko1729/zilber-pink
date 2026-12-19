import ZilberPink.BoxHilbertChoice

/-!
# Transporting an arbitrary arithmetic exceptional equation
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Coordinates
open Separation (CoeffField)
variable {n : ℕ} {E : CoeffField}

def avoids (p : Poly E n) : Set (Vec n) := {z | MvPolynomial.eval₂ (algebraMap E ℂ) z p ≠ 0}

namespace Box
variable (B : Box E n)

theorem stretch_shrink (z) : B.stretch (B.shrink z) = z :=
  B.shrink_injective (B.shrink_stretch _)

def pull : Poly E n →+* Poly E n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (B.center i) + MvPolynomial.C B.scalar * MvPolynomial.X i)

theorem eval_pull (p : Poly E n) (z : Vec n) :
    MvPolynomial.eval₂ (algebraMap E ℂ) z (B.pull p) = MvPolynomial.eval₂ (algebraMap E ℂ) (B.stretch z) p := by
  let h := MvPolynomial.eval₂Hom (algebraMap E ℂ) z
  let f := MvPolynomial.eval₂Hom (algebraMap E ℂ) (B.stretch z)
  have he : h.comp B.pull = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h,pull,f]
    · intro i
      simp [h,pull,f,stretch]
  exact DFunLike.congr_fun he p

theorem pull_nonzero {p : Poly E n} (hp : p ≠ 0) : B.pull p ≠ 0 := by
  obtain ⟨z,-,hz⟩ := region_nonempty hp
  intro h
  apply hz
  rw [← B.stretch_shrink z,← eval_pull,h,MvPolynomial.eval₂_zero]

theorem pull_region {p : Poly E n} {U : Set (Vec n)} (h : Set.MapsTo B.stretch (Metric.ball 0 3) U) :
    B.stretch '' region (B.pull p) ⊆ U ∩ avoids p := by
  rintro z ⟨t,⟨ht,ht'⟩,rfl⟩
  exact ⟨h ht,fun e => ht' ((B.eval_pull p t).trans e)⟩

end Box
end
end ZilberPink.BoxHilbert
