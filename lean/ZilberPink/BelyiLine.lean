import ZilberPink.BelyiPolynomial
import ZilberPink.BelyiModel

/-!
# A finite cover of the thrice-punctured sphere by a smaller arithmetic open of a line
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Polynomial Belyi
noncomputable section

/-- The deleted points are exactly the finite preimage of zero and one. -/
theorem exists_belyi_cover (P : Finset ℂ) (hP : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ (∀ t ∈ Q, IsAlgebraic ℚ t) ∧ Nonempty (PolynomialCover Q {0,1}) := by
  classical
  obtain ⟨p,hp⟩ := Belyi.exists_polynomial P hP
  let T : Finset ℂ := {0,1}
  have he : (T : Set ℂ) = {0,1} := by simp [T]
  rw [← he] at hp
  have hf : (value p ⁻¹' (T : Set ℂ)).Finite := by
    rw [he,show ({0,1} : Set ℂ) = {0} ∪ {1} from singleton_union.symm,preimage_union]
    exact (finite_fiber hp.1 0).union (finite_fiber hp.1 1)
  let Q := hf.toFinset
  have hQ : (Q : Set ℂ) = value p ⁻¹' (T : Set ℂ) := hf.coe_toFinset
  have hk : Pass p Q T := by
    refine ⟨hp.1,?_⟩
    rintro _ ⟨x,(hx | hx),rfl⟩
    · exact hQ.subset hx
    · exact hp.mem (Or.inr hx)
  refine ⟨Q,fun x hx => hQ.superset (hp.mem (Or.inl hx)),?_,⟨⟨p,hk,hQ⟩⟩⟩
  intro x hx
  apply algebraic_of_value hp.1
  have ht : value p x ∈ ({0,1} : Set ℂ) := he ▸ hQ.subset hx
  rcases ht with ht | ht
  · rw [ht]; exact isAlgebraic_zero
  · rw [mem_singleton_iff.mp ht]; exact isAlgebraic_one

theorem exists_belyi (P : Finset ℂ) (hP : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ∃ (Q : Finset ℂ) (f : Space Q → Space {0,1}) (hf : (model Q).RegularInCharts (model {0,1}) f),
      P ⊆ Q ∧ (∀ t ∈ Q, IsAlgebraic ℚ t) ∧ Surjective f ∧
      (∀ x, (f ⁻¹' {x}).Finite) ∧ IsCoveringMap hf.onPoints ∧
        ∃ p : Polynomial ℚ, 0 < p.natDegree ∧ ∀ x, coord (f x) = aeval (coord x) p := by
  obtain ⟨Q,hs,ha,⟨C⟩⟩ := exists_belyi_cover P hP
  exact ⟨Q,C.f,C.regular,hs,ha,C.onto,C.finite,C.cover,C.poly,C.pass.1,fun _ => rfl⟩

end
end ZilberPink.Coordinates.AffineLine
