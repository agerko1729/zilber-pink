import ZilberPink.SpectrumCoverTransfer
import ZilberPink.MotionRestrictionEquation
import ZilberPink.BelyiLine

/-!
# At most linear growth of the lattice rank under polynomial direct image
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

open Polynomial

private theorem cover_of_pass {p : Polynomial ℚ} (h : Belyi.Pass p (P : Set ℂ) (Q : Set ℂ)) :
    ∃ T : Finset ℂ, P ⊆ T ∧ ∃ e : PolynomialCover T Q, e.poly = p := by
  have ht : (Belyi.value p ⁻¹' (Q : Set ℂ)).Finite := by
    apply (Q.finite_toSet.biUnion fun z _ => Belyi.finite_fiber h.1 z).subset
    exact fun t h => mem_iUnion₂.mpr ⟨_,h,rfl⟩
  let T := ht.toFinset
  have he : (T : Set ℂ) = Belyi.value p ⁻¹' (Q : Set ℂ) := ht.coe_toFinset
  have hs : P ⊆ T := fun _ hz => he.superset (h.mem (.inl hz))
  have hp : Belyi.Pass p T Q := by
    refine ⟨h.1,?_⟩
    rintro _ ⟨z,hz|hz,rfl⟩
    · exact he.subset hz
    exact h.mem (.inr hz)
  exact ⟨T,hs,⟨p,hp,he⟩,rfl⟩

theorem sheet_count_le_degree (e : PolynomialCover P Q) {q : ℕ} (D : DirectImage.Charts e.regular q) :
    q ≤ e.poly.natDegree := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (AffineLine.Space Q))
  let f := fun i => coord (D.branch y i y)
  let p := Belyi.lifted e.poly
  have hp : p.natDegree = e.poly.natDegree := by simp [p,Belyi.lifted]
  have hn : p ≠ C (coord y) := fun h => by rw [h,natDegree_C] at hp;exact e.pass.1.ne' hp.symm
  have hm : range f ⊆ p.eval ⁻¹' {coord y} := by
    rintro _ ⟨i,rfl⟩
    change (Belyi.lifted e.poly).eval (f i) = _
    rw [Belyi.lifted_eval]
    exact congrArg coord (D.proj y i y)
  rw [preimage_eval_singleton hn] at hm
  have hi : Injective f := coord_injective.comp (D.injective y y)
  have ht := (Set.ncard_le_ncard hm (rootSet_finite _ _)).trans (ncard_rootSet_le _ _)
  have hd := (natDegree_sub_le p (C (coord y)))
  simp only [natDegree_C,max_zero,hp] at hd
  simpa [Set.ncard_range_of_injective hi] using ht.trans hd

theorem omitsDisks_of_pass {r : ℕ} (V : Variation (model P) r) (x : punctured P) {p : Polynomial ℚ}
    (h : Belyi.Pass p (P : Set ℂ) (Q : Set ℂ))
    (hq : ∀ s ≤ p.natDegree*r, ∀ W : Variation (model Q) s, OmitsDisks W (defaultMark Q)) :
    OmitsDisks V x := by
  obtain ⟨T,hs,e,he⟩ := cover_of_pass h
  obtain ⟨y⟩ := (inferInstance : Nonempty (AffineLine.Space Q))
  obtain ⟨q,⟨D⟩⟩ := e.regular.exists_directImageCharts e.cover ((model Q).point y) (e.finite y)
  let U := V.pullback (inclusion_regular hs)
  have hd : q ≤ p.natDegree := he ▸ sheet_count_le_degree e D
  have ht := hq _ (Nat.mul_le_mul_right r hd) (D.push U)
  exact (Restriction.omitsDisks_iff hs V x (defaultMark T)).mp (omitsDisks_of_push _ D U ht _)

end
end ZilberPink.ScottMotion
