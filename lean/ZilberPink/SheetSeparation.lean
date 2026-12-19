import ZilberPink.FiniteProjectionTest
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Linear forms on a bounded list of vectors

One finite list of forms works for all tuples of a given
length. For any tuple, some form in the list is nonzero
on each nonzero entry of the tuple.
-/

namespace ZilberPink.Coordinates

open MvPolynomial Set Function

variable {n N : ℕ}

private noncomputable def dotForm (a : Vec n) : Vec n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (∑ i, a i • LinearMap.proj i)

private theorem dotForm_apply (a y : Vec n) : dotForm a y = ∑ i, a i * y i := by
  change (∑ i, a i • LinearMap.proj i : Vec n →ₗ[ℂ] ℂ) y = _
  simp

private theorem exists_dot (S : Finset (Fin N)) (y : Fin N → Vec n) (hy : ∀ i ∈ S, y i ≠ 0) :
    ∃ a : Vec n, ∀ i ∈ S, dotForm a (y i) ≠ 0 := by
  classical
  let p := fun i => ∑ j, X j * C (y i j)
  have he (i) (a : Vec n) : eval a (p i) = dotForm a (y i) := by simp [p, dotForm_apply]
  have hn : ∀ i ∈ S, p i ≠ 0 := by
    intro i hi h
    apply hy i hi
    funext j
    have hh := he i (Pi.single j 1)
    simpa [h, dotForm_apply, Pi.single_apply, ite_mul] using hh.symm
  have hp : (∏ i ∈ S, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro a
  obtain ⟨i, hi, hz⟩ := h a
  simp only [map_prod, map_zero, he]
  exact Finset.prod_eq_zero hi hz

private theorem finite_dot (S : Finset (Fin N)) :
    ∃ F : Finset (Vec n), ∀ y : Fin N → Vec n, (∀ i ∈ S, y i ≠ 0) →
      ∃ a ∈ F, ∀ i ∈ S, dotForm a (y i) ≠ 0 := by
  let p (a : Vec n) : MvPolynomial (Fin N × Fin n) ℂ := ∏ i ∈ S, ∑ j, C (a j) * X (i, j)
  obtain ⟨F, hF⟩ := finite_nonzero_tests p
  refine ⟨F, fun y hy => ?_⟩
  let z := Function.uncurry y
  have he (a : Vec n) : eval z (p a) ≠ 0 ↔ ∀ i ∈ S, dotForm a (y i) ≠ 0 := by
    simp [p, z, dotForm_apply, Finset.prod_ne_zero_iff]
  obtain ⟨a, ha⟩ := exists_dot S y hy
  obtain ⟨b, hb, hz⟩ := hF z a ((he a).mpr ha)
  exact ⟨b, hb, (he b).mp hz⟩

theorem exists_finite_separators (n N : ℕ) :
    ∃ F : Finset (Vec n →L[ℂ] ℂ), ∀ (y : Vec n) (G : Fin N → Vec n),
      ∃ l ∈ F, ∀ i, l y = l (G i) → y = G i := by
  classical
  choose L hL using finite_dot (n := n) (N := N)
  refine ⟨(Finset.univ.biUnion L).image dotForm, fun y G => ?_⟩
  let S := Finset.univ.filter fun i => y ≠ G i
  obtain ⟨a, ha, he⟩ := hL S (fun i => y - G i) (fun i hi => sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
  refine ⟨dotForm a, Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, ha⟩, rfl⟩, ?_⟩
  intro i h
  by_contra hn
  exact he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩) (by rw [map_sub, h, sub_self])

end ZilberPink.Coordinates
