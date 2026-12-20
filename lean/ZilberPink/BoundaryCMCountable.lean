import ZilberPink.AffinePointPolynomial
import ZilberPink.BoundarySliceIdentity
import ZilberPink.FiniteOpenComponents

/-!
# Avoiding countably many coordinate slices in a polynomial hull
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

open AffinePrincipal MvPolynomial

private theorem avoid_closed {B : ModelObj} {D : Set B.X} (hD : IsClosed D) {ι : Type} [Countable ι]
    (R : ι → Set B.X) (hR : ∀ t, IsClosed (R t)) (hf : ∀ T : Finset ι, ∃ x ∈ D, ∀ t ∈ T, x ∉ R t) :
    ∃ x ∈ D, ∀ t, x ∉ R t := by
  classical
  letI := B.M.t1
  letI := B.M.locallyCompactSpace_points
  letI := B.M.noetherian
  let C := maximalMembers (inside D)
  letI := (finite_maximalMembers_inside hD).to_subtype
  have he : ∃ Y : C, ∀ t, ¬ (Y.val : Set B.X) ⊆ R t := by
    by_contra! h
    choose f hh using h
    obtain ⟨x,hx,hf'⟩ := hf (finite_range f).toFinset
    obtain ⟨Y,hY,hy⟩ := exists_maximal_inside hD (show point x ∈ inside D from singleton_subset_iff.mpr hx)
    exact hf' _ ((finite_range f).mem_toFinset.mpr (mem_range_self (⟨Y,hY⟩ : C))) (hh ⟨Y,hY⟩ (hy rfl))
  obtain ⟨Y,hY⟩ := he
  obtain ⟨x,hx,hn⟩ := B.M.exists_avoiding_countable Y.val (countable_range R) (by
    rintro _ ⟨t,rfl⟩
    exact ⟨hR t,hY t⟩)
  exact ⟨x,Y.property.1 hx,fun t ht => hn ⟨_,mem_range_self t,ht⟩⟩

theorem avoid_countable {A : Set (Vec k)} (j : Fin k) {S : Set (Fin k × ℂ)} (hc : S.Countable)
    (hf : ∀ T : Finset (Fin k × ℂ), (T : Set _) ⊆ S →
      ∃ y ∈ hull A, y j = 0 ∧ ∀ t ∈ T, y t.1 ≠ t.2) :
    ∃ y ∈ hull A, y j = 0 ∧ ∀ t ∈ S, y t.1 ≠ t.2 := by
  classical
  letI := hc.to_subtype
  let p : Poly k := 1
  have hp : p ≠ 0 := one_ne_zero
  let B := obj p hp
  let a : B.X → Vec k := fun x => (back p x).val
  have he (i : Fin k) (c : ℂ) : IsClosed {x | a x i = c} := by
    have hj : IsClosed {x : B.X | MvPolynomial.eval (a x) (X i - C c) = 0} := closed_zero p hp _
    simpa only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] using hj
  let D := {x | a x ∈ hull A ∧ a x j = 0}
  have hD : IsClosed D := by
    apply IsClosed.inter _ (he j 0)
    change IsClosed {x | ∀ q : Poly k, (∀ y ∈ A, eval y q = 0) → eval (a x) q = 0}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ => closed_zero p hp q
  let R := fun t : S => {x | a x t.val.1 = t.val.2}
  obtain ⟨x,hx,ht⟩ := avoid_closed (B:=B) hD R (fun t => he _ _) (by
    intro T
    obtain ⟨y,hy,hj,hh⟩ := hf (T.image Subtype.val) (by
      intro t ht
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      exact u.property)
    let v : region p := ⟨y,by simp [region,p]⟩
    have ha : a (into p v) = y := congrArg Subtype.val (back_into p v)
    refine ⟨into p v,?_,?_⟩
    · exact ⟨ha.symm ▸ hy,by rw [ha,hj]⟩
    intro t ht
    change a (into p v) t.val.1 ≠ t.val.2
    rw [ha]
    exact hh _ (Finset.mem_image_of_mem _ ht))
  exact ⟨a x,hx.1,hx.2,fun t h => ht ⟨t,h⟩⟩

end
end ZilberPink.Legendre.RealCM.Boundary
