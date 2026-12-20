import ZilberPink.PhysicalIndexChains

/-! A basis with triangular Jordan data, retaining the level of each column. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open Module.End

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : End ℂ V)

private theorem nilpotent_levels (h : IsNilpotent f) :
    ∃ (I : Type) (_ : Fintype I) (v : I → V) (d : I → ℕ), Fintype.card I = finrank ℂ V ∧
      Submodule.span ℂ (Set.range v) = ⊤ ∧ ∀ i, f (v i) = 0 ∨ ∃ j, d j < d i ∧ f (v i) = v j := by
  let e := (finBasis ℂ V).equivFun
  let A := Matrix.toLinAlgEquiv'.symm ((e.conjAlgEquiv ℂ) f)
  have he (v) : A.mulVec v = e (f (e.symm v)) := LinearMap.toMatrix'_mulVec _ _
  have ha : IsNilpotent A := (h.map (e.conjAlgEquiv ℂ)).map Matrix.toLinAlgEquiv'.symm
  obtain ⟨k,l,v,hv,hc,hs⟩ := Chains.exists_chains A ha ⊤ (fun _ _ => Submodule.mem_top)
  let I := Σ i, Fin (l i + 1)
  let w := Chains.vectors A l v
  refine ⟨I,inferInstance,e.symm ∘ w,(fun i => l i.1 - i.2.val),?_,?_,?_⟩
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
    refine ⟨⟨i,⟨j.val+1,hu⟩⟩,by dsimp; omega,e.injective ?_⟩
    simpa only [Function.comp_apply,e.apply_symm_apply] using hk
  left
  apply e.injective
  rw [Function.comp_apply,hk,show j.val+1=l i+1 by have := j.isLt; omega,hv,map_zero]

private def HasChains : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → V) (d : I → ℕ) (c : I → ℂ), Fintype.card I = finrank ℂ V ∧
    Submodule.span ℂ (Set.range v) = ⊤ ∧ ∀ i, f (v i) = c i • v i ∨
      ∃ j, d j < d i ∧ f (v i) = c i • v i + v j

private theorem chains_zero (h : finrank ℂ V = 0) : HasChains f := by
  refine ⟨Fin 0,inferInstance,Fin.elim0,Fin.elim0,Fin.elim0,h.symm,?_,fun i => i.elim0⟩
  apply top_unique
  rw [Submodule.finrank_eq_zero.mp ((finrank_top ℂ V).trans h)]
  exact bot_le

private theorem has_chains : HasChains f := by
  generalize hd : finrank ℂ V = m
  induction m using Nat.strong_induction_on generalizing V with
  | h m ih =>
    by_cases hn : finrank ℂ V = 0
    · exact chains_zero f hn
    have hp := Nat.pos_of_ne_zero hn
    letI : Nontrivial V := finrank_pos_iff.mp hp
    obtain ⟨t,ht⟩ := f.exists_eigenvalue
    let L := f.genEigenspace t (finrank ℂ V)
    let R := f.genEigenrange t (finrank ℂ V)
    have hdim : finrank ℂ R + finrank ℂ L = finrank ℂ V := by
      unfold R L
      rw [genEigenspace_nat,genEigenrange_nat]
      exact LinearMap.finrank_range_add_finrank_ker _
    have hl : 0 < finrank ℂ L := pos_finrank_genEigenspace_of_hasEigenvalue ht hp
    let g : End ℂ R := f.restrict fun _ hx => map_genEigenrange_le (Submodule.mem_map_of_mem hx)
    have hg : HasChains g := ih _ (by omega) g rfl
    obtain ⟨I,hi,v,d,c,hv,hV,he⟩ := hg
    obtain ⟨J,hj,w,e,hw,hW,hk⟩ := nilpotent_levels _ (isNilpotent_restrict_genEigenspace_nat f t (finrank ℂ V))
    let b : I ⊕ J → V := Sum.elim (fun i => (v i).val) (fun j => (w j).val)
    refine ⟨I ⊕ J,inferInstance,b,Sum.elim d e,Sum.elim c (fun _ => t),by rw [Fintype.card_sum,hv,hw];exact hdim,?_,?_⟩
    · apply top_unique
      rw [← Submodule.eq_top_of_disjoint R L hdim.ge (generalized_eigenvec_disjoint_range_ker f t)]
      apply sup_le
      · rw [← Submodule.map_subtype_top R,← hV,Submodule.map_span]
        exact Submodule.span_mono (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨.inl i,rfl⟩)
      rw [← Submodule.map_subtype_top L,← hW,Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨.inr i,rfl⟩)
    rintro (i|j)
    · rcases he i with h|⟨k,hd,h⟩
      · exact .inl (congrArg Subtype.val h)
      exact .inr ⟨.inl k,hd,congrArg Subtype.val h⟩
    rcases hk j with h|⟨k,hd,h⟩
    · exact .inl (sub_eq_zero.mp (congrArg Subtype.val h))
    exact .inr ⟨.inr k,hd,sub_eq_iff_eq_add'.mp (congrArg Subtype.val h)⟩

variable {r : ℕ}

/-- Columns in Jordan chains. The level strictly decreases along each off-diagonal arrow. -/
structure Frame (A : Mat r) where
  B : Mat r
  det : B.det ≠ 0
  level : Fin r → ℕ
  diag : Fin r → ℂ
  chain : ∀ i, A.mulVec (B.col i) = diag i • B.col i ∨
    ∃ j, level j < level i ∧ A.mulVec (B.col i) = diag i • B.col i + B.col j

theorem exists_frame (A : Mat r) : Nonempty (Frame A) := by
  classical
  obtain ⟨I,hi,v,d,c,hc,hs,hv⟩ := has_chains A.mulVecLin
  let e : Fin r ≃ I := Fintype.equivOfCardEq (by simpa using hc.symm)
  let B : Mat r := fun i j => v (e j) i
  have hh : B.mulVecLin.range = ⊤ := by
    rw [range_mulVecLin,show B.col = v ∘ e from rfl,e.surjective.range_comp,hs]
  have hn : IsUnit B.det := (isUnit_iff_isUnit_det B).mp
    (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hh))
  refine ⟨⟨B,hn.ne_zero,d ∘ e,c ∘ e,fun i => ?_⟩⟩
  rcases hv (e i) with h|⟨j,hd,h⟩
  · exact .inl h
  obtain ⟨l,rfl⟩ := e.surjective j
  exact .inr ⟨l,hd,h⟩

end
end ZilberPink.AdjointMotion
