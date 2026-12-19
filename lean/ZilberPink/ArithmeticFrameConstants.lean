import ZilberPink.ArithmeticFrameRatio
import ZilberPink.RiemannArithmeticField

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {f : M.Ω → ℂ}

abbrev Equation (n : ℕ) := MvPolynomial (Fin (n+1)) K

/-- The nonvanishing denominators of this finite list cover the curve. -/
structure Formulas (M : Model P n) (f : M.Ω → ℂ) where
  pairs : Finset (Equation n × Equation n)
  covers : ∀ x, ∃ u ∈ pairs, ev M x u.2 ≠ 0
  value : ∀ u ∈ pairs, ∀ y, ev M y u.1 = f y * ev M y u.2

theorem Regular.formulas (hf : Regular M f) : Nonempty (Formulas M f) := by
  classical
  choose p q hq hp using hf
  obtain ⟨F,hF,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range q)).mp
    (show (Ideal.span (range q)).FG from IsNoetherian.noetherian _)
  have hs (x) : ∃ a ∈ F, ev M x a ≠ 0 := by
    by_contra! hn
    have hm : range q ⊆ RingHom.ker (ev M x) := by
      rw [← Submodule.span_le,he,Submodule.span_le]
      exact hn
    exact hq x (hm (mem_range_self x))
  choose y hy using fun a : F => hF a.property
  let A (a : F) := (p (y a),a.val)
  refine ⟨⟨Finset.univ.image A,fun x => ?_,fun u hu t => ?_⟩⟩
  · obtain ⟨a,ha,ht⟩ := hs x
    refine ⟨A ⟨a,ha⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    change ev M x a ≠ 0
    exact ht
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  simpa only [A,hy] using hp (y a) t

/-- Coefficients of the numerators and denominators lie in L. -/
def Formulas.Over (D : Formulas M f) (L : IntermediateField ℚ K) : Prop :=
  ∀ u ∈ D.pairs, ∀ e, u.1.coeff e ∈ L ∧ u.2.coeff e ∈ L

/-- Finitely many functions have a common number field of formulas. -/
theorem exists_field {I : Type} [Finite I] {u : I → M.Ω → ℂ} (hu : ∀ i, Regular M (u i)) :
    ∃ L : IntermediateField ℚ K, FiniteDimensional ℚ L ∧ ∀ i, ∃ D : Formulas M (u i), D.Over L := by
  classical
  haveI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  letI := Fintype.ofFinite I
  let D i := (hu i).formulas.some
  let coeffs (p : Equation n) := insert 0 (p.support.image p.coeff)
  let T := Finset.univ.biUnion fun i => (D i).pairs.biUnion fun p => coeffs p.1 ∪ coeffs p.2
  let L := IntermediateField.adjoin ℚ (T : Set K)
  have hL : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (fun a _ => Algebra.IsIntegral.isIntegral a)
  have he (p : Equation n) (e) : p.coeff e ∈ coeffs p := by
    by_cases ht : e ∈ p.support
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
    rw [MvPolynomial.notMem_support_iff.mp ht]
    exact Finset.mem_insert_self _ _
  refine ⟨L,hL,fun i => ⟨D i,fun p hp e => ?_⟩⟩
  have hk {a} (ha : a ∈ coeffs p.1 ∪ coeffs p.2) : a ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨p,hp,ha⟩⟩)
  exact ⟨hk (Finset.mem_union_left _ (he _ e)),hk (Finset.mem_union_right _ (he _ e))⟩

theorem Regular.algebraic (hf : Regular M f) (h : M.IsArithmetic)
    {x : M.Ω} (hx : IsAlgebraic ℚ (M.π x).val) : IsAlgebraic ℚ (f x) := by
  let t (i : Fin (n+1)) : K := ⟨_,mem_algebraicClosure_iff.mpr (h.layer hx ⟨x,rfl⟩ i)⟩
  have ht (q : Equation n) : ev M x q ∈ K := by
    have he := MvPolynomial.map_eval inc t q
    rw [MvPolynomial.eval_map] at he
    rw [show ev M x q = inc (MvPolynomial.eval t q) from he.symm]
    exact (MvPolynomial.eval t q).property
  obtain ⟨p,q,hq,hp⟩ := hf x
  rw [← (div_eq_iff hq).mpr (hp x)]
  exact mem_algebraicClosure_iff.mp (K.div_mem (ht p) (ht q))

end
end ZilberPink.ArithmeticFrame
