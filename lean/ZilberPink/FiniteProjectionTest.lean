import ZilberPink.GoodProjection
import ZilberPink.ConeEquations

/-!
# Finitely many projections testing all tangent spaces

Injectivity on a parametrized plane is detected by a
determinant polynomial in the matrix of the parametrization.
Noetherianity reduces an arbitrary family of such tests to
a finite subfamily.
-/

namespace ZilberPink.Coordinates

open Set Function Module

theorem finite_nonzero_tests {σ ι : Type*} [Finite σ] (p : ι → MvPolynomial σ ℂ) :
    ∃ F : Finset ι, ∀ (x : σ → ℂ) (i : ι), MvPolynomial.eval x (p i) ≠ 0 →
      ∃ j ∈ F, MvPolynomial.eval x (p j) ≠ 0 := by
  classical
  have hf : (Ideal.span (range p)).FG := IsNoetherian.noetherian _
  obtain ⟨T, hT, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range p)).mp hf
  choose a ha using fun t : T => hT t.property
  refine ⟨Finset.univ.image a, fun x i hi => ?_⟩
  by_contra! h
  have hk : range p ⊆ RingHom.ker (MvPolynomial.eval x) := by
    rw [← Submodule.span_le, he, Submodule.span_le]
    intro v hv
    have h' := h (a ⟨v, hv⟩) (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
    rwa [ha] at h'
  exact hi (hk (mem_range_self i))

variable {n k : ℕ}

private noncomputable def testMatrix (π : Vec n →L[ℂ] Vec k) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n × Fin k) ℂ) :=
  fun i j => ∑ t, MvPolynomial.C (LinearMap.toMatrix' π.toLinearMap i t) * MvPolynomial.X (t, j)

private theorem testMatrix_iff (π : Vec n →L[ℂ] Vec k) (L : Vec k →L[ℂ] Vec n) :
    MvPolynomial.eval (fun t => LinearMap.toMatrix' L.toLinearMap t.1 t.2) (testMatrix π).det ≠ 0 ↔
      Injective (π ∘ L) := by
  let e := MvPolynomial.eval (fun t : Fin n × Fin k => LinearMap.toMatrix' L.toLinearMap t.1 t.2)
  let B := LinearMap.toMatrix' π.toLinearMap * LinearMap.toMatrix' L.toLinearMap
  have he : e.mapMatrix (testMatrix π) = B := by
    ext i j
    change e (testMatrix π i j) = ∑ t, LinearMap.toMatrix' π.toLinearMap i t * LinearMap.toMatrix' L.toLinearMap t j
    simp [e, testMatrix]
  have hb : B.mulVec = π ∘ L := by
    funext u
    simp only [B, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  change e (testMatrix π).det ≠ 0 ↔ _
  rw [e.map_det, he, ← hb, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

theorem CompactImagePresentation.exists_projection_tests {S : Set (Vec n)} {x : Vec n}
    (P : CompactImagePresentation S x k) (hk : k ≤ n) :
    ∃ F : Finset (Vec n →L[ℂ] Vec k), (∀ π ∈ F, P.Good π) ∧
      ∀ L : Vec k →L[ℂ] Vec n, Injective L → ∃ π ∈ F, Injective (π ∘ L) := by
  classical
  let T := {π : Vec n →L[ℂ] Vec k | P.Good π}
  obtain ⟨F, hF⟩ := finite_nonzero_tests (fun π : T => (testMatrix π.val).det)
  refine ⟨F.image Subtype.val, ?_, fun L hL => ?_⟩
  · intro π hπ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hπ
    exact t.property
  let B := L.toLinearMap.range
  have hb : finrank ℂ B ≤ k := by
    simpa using (LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL).le
  obtain ⟨π, hπ, hi⟩ := P.exists_good_projection hk {B} (countable_singleton _) (by simpa using hb)
  have hj : Injective (π ∘ L) := fun y z he => hL (hi B (mem_singleton B) ⟨y, rfl⟩ ⟨z, rfl⟩ he)
  obtain ⟨q, hq, he⟩ := hF _ ⟨π, hπ⟩ ((testMatrix_iff π L).mpr hj)
  exact ⟨q.val, Finset.mem_image.mpr ⟨q, hq, rfl⟩, (testMatrix_iff _ L).mp he⟩

end ZilberPink.Coordinates
