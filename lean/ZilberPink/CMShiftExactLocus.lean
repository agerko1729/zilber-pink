import ZilberPink.CMShiftExactPrincipal
import ZilberPink.LegendreShiftPair

/-!
# No simultaneous exceptional parameters on the shifted Legendre curve
-/

namespace ZilberPink.Legendre

open Set Coordinates AffineLine
noncomputable section

theorem neg_not_exceptional {x : ℂ} (hx : x ∈ exceptional) : -x ∉ exceptional := by
  classical
  intro hy
  let T := (range fun σ : ℂ ≃+* ℂ => σ x) ∪ (range fun σ : ℂ ≃+* ℂ => σ (-x))
  have hf : T.Finite := (finite_conjugates (exceptional_algebraic hx)).union
    (finite_conjugates (exceptional_algebraic hy))
  have hE : T ⊆ exceptional := by
    rintro _ (⟨σ,rfl⟩ | ⟨σ,rfl⟩)
    · exact exceptional_stable hx σ
    exact exceptional_stable hy σ
  have ht (τ : ℂ ≃+* ℂ) (u : ℂ) (hu : u ∈ T) : τ (-u) ∈ T := by
    rcases hu with ⟨σ,rfl⟩ | ⟨σ,rfl⟩
    · exact Or.inr ⟨σ.trans τ,congrArg τ (map_neg σ x)⟩
    refine Or.inl ⟨σ.trans τ,?_⟩
    change τ (σ x) = τ (-σ (-x))
    rw [map_neg σ,neg_neg]
  obtain ⟨u,hu,hm⟩ := hf.toFinset.exists_max_image discIndex
    ⟨x,hf.mem_toFinset.mpr (Or.inl ⟨RingEquiv.refl _,rfl⟩)⟩
  have he := hf.mem_toFinset.mp hu
  exact opposite_of_max_false (hE he) (hE (ht (RingEquiv.refl _) u he))
    (fun σ => hm _ (hf.mem_toFinset.mpr (ht σ u he)))

theorem shifted_not_exceptional {x : ℂ} (hx : x ∈ exceptional) : x-1 ∉ exceptional := by
  have hs : S x ∈ exceptional := by
    have h₀ : S x ≠ 0 := sub_ne_zero.mpr hx.2.1.symm
    have h₁ : S x ≠ 1 := by simpa [S] using hx.1
    rw [exceptional_iff_singular_modulus h₀ h₁,jInvariant_S]
    exact (exceptional_iff_singular_modulus hx.1 hx.2.1).mp hx
  rw [show x-1 = -S x by unfold S; ring]
  exact neg_not_exceptional hs

theorem simultaneousQuadratic_empty : simultaneousQuadratic = ∅ := by
  rw [simultaneousQuadratic_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  have hx : coord x - 0 ∈ exceptional := h.1
  rw [sub_zero] at hx
  exact shifted_not_exceptional hx h.2

theorem pair_numerical_empty : pair.data.numerical = ∅ := by
  ext Y
  simp [pair_numerical_iff,simultaneousQuadratic_empty]

theorem pair_numerical_locus_empty : locus pair.data.numerical = ∅ :=
  pair_locus_numerical.trans simultaneousQuadratic_empty

namespace PeriodSquare.AffineGraph

theorem empty_minus_one : (curve one_ne_zero (-1) : Set Plane) ∩ PeriodSquare.simultaneous = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hy,hz⟩
  have he : coord x.snd = coord x.fst-1 := by
    simpa only [one_mul,sub_eq_add_neg] using (mem_curve one_ne_zero (-1) x).mp hx
  change coord x.snd ∈ exceptional at hz
  exact shifted_not_exceptional hy (he ▸ hz)

end PeriodSquare.AffineGraph
end
end ZilberPink.Legendre
