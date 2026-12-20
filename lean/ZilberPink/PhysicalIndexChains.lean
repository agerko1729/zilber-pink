import ZilberPink.ACTChains
import ZilberPink.PlaneComparisonSpectrum

/-!
# Bases of chains with rational eigenvalues

The columns need not themselves be rational. The
relations for the operator in the resulting basis
are rational and thus survive any automorphism.
-/

namespace ZilberPink.Fuchsian.Physical

open Module Module.End Matrix Coordinates
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : End ℂ V)

private theorem nilpotent_basis (h : IsNilpotent f) :
    ∃ (I : Type) (_ : Fintype I) (v : I → V), Fintype.card I = finrank ℂ V ∧
      Submodule.span ℂ (Set.range v) = ⊤ ∧ ∀ i, f (v i) = 0 ∨ ∃ j, f (v i) = v j := by
  let e := (finBasis ℂ V).equivFun
  let A := Matrix.toLinAlgEquiv'.symm ((e.conjAlgEquiv ℂ) f)
  have he (v) : A.mulVec v = e (f (e.symm v)) := LinearMap.toMatrix'_mulVec _ _
  have ha : IsNilpotent A := (h.map (e.conjAlgEquiv ℂ)).map Matrix.toLinAlgEquiv'.symm
  obtain ⟨k,l,v,hv,hc,hs⟩ := Chains.exists_chains A ha ⊤ (fun _ _ => Submodule.mem_top)
  let I := Σ i, Fin (l i + 1)
  let w := Chains.vectors A l v
  refine ⟨I,inferInstance,e.symm ∘ w,?_,?_,?_⟩
  · simpa [I,Fintype.card_sigma] using hc
  · have ht : Submodule.span ℂ (Set.range w) = ⊤ := top_unique hs
    change Submodule.span ℂ (Set.range (e.symm.toLinearMap ∘ w)) = ⊤
    rw [Set.range_comp,← Submodule.map_span e.symm.toLinearMap,ht]
    exact top_unique fun x _ => ⟨e x,Submodule.mem_top,e.symm_apply_apply x⟩
  rintro ⟨i,j⟩
  have hk : e (f (e.symm (w ⟨i,j⟩))) = (A^(j.val+1)).mulVec (v i) := by
    rw [← he,pow_succ',← mulVec_mulVec]
    rfl
  by_cases hu : j.val+1 < l i+1
  · right
    refine ⟨⟨i,⟨j.val+1,hu⟩⟩,e.injective ?_⟩
    simpa only [Function.comp_apply,e.apply_symm_apply] using hk
  left
  apply e.injective
  rw [Function.comp_apply,hk,show j.val+1=l i+1 by have := j.isLt; omega,hv,map_zero]

def rationalAction : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → V), Fintype.card I = finrank ℂ V ∧
    Submodule.span ℂ (Set.range v) = ⊤ ∧ ∀ i, ∃ q : ℚ,
      f (v i) = (q:ℂ) • v i ∨ ∃ j, f (v i) = (q:ℂ) • v i + v j

private theorem rationalAction_zero (h : finrank ℂ V = 0) : rationalAction f := by
  refine ⟨Fin 0,inferInstance,Fin.elim0,h.symm,?_,fun i => i.elim0⟩
  apply top_unique
  rw [Submodule.finrank_eq_zero.mp ((finrank_top ℂ V).trans h)]
  exact bot_le

theorem rationalAction_of_spectrum (hs : ∀ (v : V) (t : ℂ), v ≠ 0 → f v = t • v → ∃ c : ℚ, t = c) :
    rationalAction f := by
  generalize hd : finrank ℂ V = m
  induction m using Nat.strong_induction_on generalizing V with
  | h m ih =>
    by_cases hn : finrank ℂ V = 0
    · exact rationalAction_zero f hn
    have hp := Nat.pos_of_ne_zero hn
    letI : Nontrivial V := finrank_pos_iff.mp hp
    obtain ⟨t,ht⟩ := f.exists_eigenvalue
    obtain ⟨u,hu⟩ := ht.exists_hasEigenvector
    obtain ⟨c,hc⟩ := hs u t hu.2 hu.apply_eq_smul
    let L := f.genEigenspace t (finrank ℂ V)
    let R := f.genEigenrange t (finrank ℂ V)
    have hdim : finrank ℂ R + finrank ℂ L = finrank ℂ V := by
      unfold R L
      rw [genEigenspace_nat,genEigenrange_nat]
      exact LinearMap.finrank_range_add_finrank_ker _
    have hl : 0 < finrank ℂ L := pos_finrank_genEigenspace_of_hasEigenvalue ht hp
    let g : End ℂ R := f.restrict fun _ hx => map_genEigenrange_le (Submodule.mem_map_of_mem hx)
    have hg : rationalAction g := ih _ (by omega) g
      (fun x t hn he => hs x.val t (fun h => hn (Subtype.ext h)) (congrArg Subtype.val he)) rfl
    obtain ⟨I,hi,v,hv,hV,he⟩ := hg
    obtain ⟨J,hj,w,hw,hW,hk⟩ := nilpotent_basis _ (isNilpotent_restrict_genEigenspace_nat f t (finrank ℂ V))
    let b : I ⊕ J → V := Sum.elim (fun i => (v i).val) (fun j => (w j).val)
    refine ⟨I ⊕ J,inferInstance,b,by rw [Fintype.card_sum,hv,hw];exact hdim,?_,?_⟩
    · apply top_unique
      rw [← Submodule.eq_top_of_disjoint R L hdim.ge (generalized_eigenvec_disjoint_range_ker f t)]
      apply sup_le
      · rw [← Submodule.map_subtype_top R,← hV,Submodule.map_span]
        exact Submodule.span_mono (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨.inl i,rfl⟩)
      rw [← Submodule.map_subtype_top L,← hW,Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨.inr i,rfl⟩)
    rintro (i|j)
    · obtain ⟨q,h|⟨k,h⟩⟩ := he i
      · exact ⟨q,.inl (congrArg Subtype.val h)⟩
      exact ⟨q,.inr ⟨.inl k,congrArg Subtype.val h⟩⟩
    refine ⟨c,?_⟩
    rw [← hc]
    rcases hk j with h|⟨k,h⟩
    · exact .inl (sub_eq_zero.mp (congrArg Subtype.val h))
    exact .inr ⟨.inr k,sub_eq_iff_eq_add'.mp (congrArg Subtype.val h)⟩

end
end ZilberPink.Fuchsian.Physical
