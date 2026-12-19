import ZilberPink.FFComposition
import ZilberPink.FFColumns
import ZilberPink.EASaturation

/-! # Saturation of a disjoint sum of lattice inclusions -/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Module

variable {r s t : ℕ} (E : IntegralEmbedding r s) (F : IntegralEmbedding r t)

/-- Saturate the joined columns and recover their original
coordinates by an invertible change of basis. -/
theorem exists_saturated_join (hd : Disjoint E.space F.space) :
    ∃ (G : IntegralEmbedding r (s + t)) (J : Mat (s + t)),
      G.space = E.space ⊔ F.space ∧ J.det ≠ 0 ∧ G.A * J = E.joinColumns F := by
  let A := E.joinColumns F
  have hr (σ : ℂ ≃+* ℂ) (v : Vec r) (hv : v ∈ A.mulVecLin.range) : σ ∘ v ∈ A.mulVecLin.range := by
    obtain ⟨u, rfl⟩ := hv
    refine ⟨σ ∘ u, funext fun i => ?_⟩
    have he : A.map σ.toRingHom = A := E.rational_joinColumns F σ
    change A.mulVec (σ.toRingHom ∘ u) i = σ.toRingHom (A.mulVec u i)
    simpa only [he] using (σ.toRingHom.map_mulVec A u i).symm
  obtain ⟨p, B, L, hL, hB⟩ := exists_integral_embedding A.mulVecLin.range hr
  let G : IntegralEmbedding r p := ⟨B, L, hL⟩
  change G.space = A.mulVecLin.range at hB
  have hp : p = s + t := by
    rw [← G.finrank_space, hB, LinearMap.finrank_range_of_inj (f := A.mulVecLin) (E.injective_joinColumns F hd)]
    simp
  subst p
  let J := G.L * A
  have he : G.A * J = A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, show J = G.L * A from rfl, ← Matrix.mulVec_mulVec]
    exact G.project (hB.symm ▸ (show A.mulVec v ∈ A.mulVecLin.range from ⟨v, rfl⟩))
  have hi : Function.Injective J.mulVec := by
    intro v u hu
    apply E.injective_joinColumns F hd
    change A.mulVec v = A.mulVec u
    simpa only [Matrix.mulVec_mulVec, he] using congrArg G.A.mulVec hu
  exact ⟨G, J, hB.trans (E.range_joinColumns F),
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero, he⟩

end ZilberPink.Coordinates.IntegralEmbedding
