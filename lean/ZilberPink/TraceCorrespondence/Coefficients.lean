import Mathlib.RingTheory.Nullstellensatz
import ZilberPink.CurveCoverGeneric

/-!
# Normal subgroups fixing finite tuples

Over a countable algebraically closed field, specialize a tuple to
base-field points with the same answers to finitely many polynomial
tests. A prime ideal of eventual relations realizes all these tests
simultaneously in ℂ. Each automorphism then agrees on the tuple
with an automorphism fixing a conjugate tuple.
-/

namespace ZilberPink
open MvPolynomial Function Set Filter
open private conjugate_homs from ZilberPink.TupleOrbits
noncomputable section
variable (K : Type) [Field K] [Algebra K ℂ] {I : Type} [Fintype I]

private theorem base_point [IsAlgClosed K] (x : I → ℂ) (s : Finset (MvPolynomial I K)) :
    ∃ y : I → K, ∀ p ∈ s, aeval y p = 0 ↔ aeval x p = 0 := by
  classical
  let J := RingHom.ker (aeval (R:=K) x).toRingHom
  haveI : J.IsPrime := RingHom.ker_isPrime _
  let t := s.filter (fun p => aeval x p ≠ 0)
  let f := ∏ p ∈ t, p
  have hn : f ∉ J := by
    change aeval x f ≠ 0
    rw [show f = ∏ p ∈ t, p from rfl,map_prod,Finset.prod_ne_zero_iff]
    exact fun p hp => (Finset.mem_filter.mp hp).2
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) J] at hn
  change ¬ ∀ y ∈ zeroLocus K J, aeval y f = 0 at hn
  push Not at hn
  obtain ⟨y,hy,hf⟩ := hn
  rw [show f = ∏ p ∈ t, p from rfl,map_prod,Finset.prod_ne_zero_iff] at hf
  refine ⟨y,fun p hp => ⟨fun h => ?_,hy p⟩⟩
  by_contra h'
  exact hf p (Finset.mem_filter.mpr ⟨hp,h'⟩) h

variable [Countable K]

private theorem conjugate_tuples {x y : I → ℂ}
    (h : ∀ p : MvPolynomial I K, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = y := by
  open Cardinal in
    haveI : Countable (MvPolynomial I K) := mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
    obtain ⟨σ,hσ⟩ := conjugate_homs (aeval (R:=K) x).toRingHom (aeval y).toRingHom (SetLike.ext h)
    have he (u : K) : σ (algebraMap K ℂ u) = algebraMap K ℂ u := by simpa using hσ (C u)
    refine ⟨AlgEquiv.ofRingEquiv he,funext fun i => ?_⟩
    change σ (x i) = y i
    simpa using hσ (X i)

private theorem realize_tests {α : Type} (U : Ultrafilter α) (x : α → I → ℂ) :
    ∃ y : I → ℂ, ∀ p : MvPolynomial I K, aeval y p = 0 ↔ ∀ᶠ i in (U : Filter α), aeval (x i) p = 0 := by
  classical
  let e := Fintype.equivFin I
  let a i := aeval (R:=K) (x i ∘ e.symm)
  let J : Ideal (MvPolynomial (Fin (Fintype.card I)) K) :=
    { carrier := {p | ∀ᶠ i in (U : Filter α), a i p = 0}
      zero_mem' := .of_forall fun i => map_zero (a i)
      add_mem' := fun hp hq => (hp.and hq).mono fun i h => by rw [map_add,h.1,h.2,add_zero]
      smul_mem' := fun p q hq => hq.mono fun i h => by rw [smul_eq_mul,map_mul,h,mul_zero] }
  have hp : J.IsPrime := by
    refine ⟨?_,?_⟩
    · intro h
      have hh : 1 ∈ J := by rw [h]; trivial
      obtain ⟨i,hi⟩ := Filter.Eventually.exists hh
      exact one_ne_zero ((map_one (a i)).symm.trans hi)
    intro p q h
    exact Ultrafilter.eventually_or.mp (Filter.Eventually.mono h fun i hi => by rwa [map_mul,mul_eq_zero] at hi)
  obtain ⟨y,hy⟩ := Specialization.exists_point_of_prime K J hp
  refine ⟨y ∘ e,fun p => ?_⟩
  have h := hy (rename e p)
  change aeval y (rename e p) = 0 ↔ ∀ᶠ i in (U : Filter α), a i (rename e p) = 0 at h
  simpa only [a,aeval_rename,comp_assoc,Equiv.symm_comp_self,comp_id] using h

omit [Countable K] [Fintype I] in
private theorem act_zero (σ : ℂ ≃ₐ[K] ℂ) (u : I → ℂ) (p : MvPolynomial I K) :
    aeval (σ ∘ u) p = 0 ↔ aeval u p = 0 := by
  have hh : aeval (σ ∘ u) p = σ (aeval u p) := (comp_aeval_apply u σ.toAlgHom p).symm
  rw [hh,map_eq_zero_iff σ σ.injective]

private theorem realize_extension {J α : Type} [Fintype J] (U : Ultrafilter α)
    (x : I → ℂ) (z : α → J → ℂ) :
    ∃ y : J → ℂ, ∀ p : MvPolynomial (I ⊕ J) K,
      aeval (Sum.elim x y) p = 0 ↔ ∀ᶠ i in (U : Filter α), aeval (Sum.elim x (z i)) p = 0 := by
  obtain ⟨v,hv⟩ := realize_tests K U (fun i => Sum.elim x (z i))
  have hk (p : MvPolynomial I K) : aeval (v ∘ Sum.inl) p = 0 ↔ aeval x p = 0 := by
    have h := hv (rename Sum.inl p)
    simp only [aeval_rename] at h
    change aeval (v ∘ Sum.inl) p = 0 ↔ ∀ᶠ _ in (U : Filter α), aeval x p = 0 at h
    exact h.trans eventually_const
  obtain ⟨σ,hσ⟩ := conjugate_tuples K hk
  let y := σ ∘ v ∘ Sum.inr
  have hh : Sum.elim x y = σ ∘ v := by
    funext t
    cases t with
    | inl i => exact (congrFun hσ i).symm
    | inr j => rfl
  exact ⟨y,fun p => by rw [hh,act_zero]; exact hv p⟩

private theorem agree_fix_conjugate [IsAlgClosed K] (x : I → ℂ) (g : ℂ ≃ₐ[K] ℂ) :
    ∃ f d : ℂ ≃ₐ[K] ℂ, (∀ i, d (x i) = g (x i)) ∧ (∀ i, d (f (x i)) = f (x i)) := by
  classical
  let L := Finset (MvPolynomial I K)
  choose t ht using base_point K x
  let z (s : L) := algebraMap K ℂ ∘ t s
  let U := Ultrafilter.of (atTop : Filter L)
  let q := Sum.elim x (g ∘ x)
  obtain ⟨y,hy⟩ := realize_extension K U q z
  have hxy (p : MvPolynomial I K) : aeval x p = 0 ↔ aeval y p = 0 := by
    have h := hy (rename Sum.inr p)
    simp only [aeval_rename] at h
    change aeval y p = 0 ↔ ∀ᶠ s in (U : Filter L), aeval (z s) p = 0 at h
    have he : ∀ᶠ s in (U : Filter L), aeval (z s) p = 0 ↔ aeval x p = 0 := by
      filter_upwards [(eventually_ge_atTop ({p} : L)).filter_mono (Ultrafilter.of_le _)] with s hs
      have hh : aeval (z s) p = algebraMap K ℂ (aeval (t s) p) :=
        (comp_aeval_apply (t s) (Algebra.ofId K ℂ) p).symm
      rw [hh,map_eq_zero_iff _ (algebraMap K ℂ).injective]
      exact ht s p (hs (Finset.mem_singleton_self _))
    exact (h.trans ((eventually_congr he).trans eventually_const)).symm
  obtain ⟨f,hf⟩ := conjugate_tuples K hxy
  have hh (i : I → I ⊕ I) (p : MvPolynomial (I ⊕ I) K) :
      aeval (Sum.elim (q ∘ i) y) p = 0 ↔ ∀ᶠ s in (U : Filter L), aeval (Sum.elim (q ∘ i) (z s)) p = 0 := by
    have he (u : I → ℂ) : Sum.elim q u ∘ Sum.map i id = Sum.elim (q ∘ i) u := by
      funext t
      cases t <;> rfl
    simpa only [aeval_rename,he] using hy (rename (Sum.map i id) p)
  have eqn (p : MvPolynomial (I ⊕ I) K) :
      aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (g ∘ x) y) p = 0 := by
    refine (hh Sum.inl p).trans ((eventually_congr (.of_forall fun s => ?_)).trans (hh Sum.inr p).symm)
    change aeval (Sum.elim x (z s)) p = 0 ↔ aeval (Sum.elim (g ∘ x) (z s)) p = 0
    have he : Sum.elim (g ∘ x) (z s) = g ∘ Sum.elim x (z s) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact (g.commutes _).symm
    rw [he,act_zero]
  obtain ⟨d,hd⟩ := conjugate_tuples K eqn
  rw [←hf] at hd
  exact ⟨f,d,fun i => congrFun hd (.inl i),fun i => congrFun hd (.inr i)⟩

/-- A finite tuple stabilizer normally generates the automorphism group. -/
theorem normal_eq_top_of_fixing [IsAlgClosed K] (H : Subgroup (ℂ ≃ₐ[K] ℂ)) [hn : H.Normal]
    (s : Finset ℂ) (h : ∀ σ : ℂ ≃ₐ[K] ℂ, (∀ t ∈ s, σ t = t) → σ ∈ H) : H = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨f,d,hd,hf⟩ := agree_fix_conjugate K (Subtype.val : s → ℂ) g
  have hm : f⁻¹ * d * f ∈ H := h _ fun t ht => by
    change f.symm (d (f t)) = t
    rw [show d (f t) = f t from hf ⟨t,ht⟩,f.symm_apply_apply]
  have he : d ∈ H := by simpa [mul_assoc] using hn.conj_mem _ hm f
  have hg : d⁻¹ * g ∈ H := h _ fun t ht => by
    change d.symm (g t) = t
    rw [show g t = d t from (hd ⟨t,ht⟩).symm,d.symm_apply_apply]
  simpa using H.mul_mem he hg

end
end ZilberPink

/-!
## Finite algebraic parameters for a complex tuple

An automorphism of a countable field embedded in ℂ lifts while
fixing a given tuple if it fixes the coefficients of generators
of the tuple's relation ideal.
-/

namespace ZilberPink
open Cardinal MvPolynomial Set
open private conjugate_homs from ZilberPink.TupleOrbits
noncomputable section

theorem tuple_lift (L : Type) [Field L] [Countable L] [Algebra L ℂ] (s : Finset ℂ) :
    ∃ A : Finset L, ∀ g : L ≃+* L, (∀ a ∈ A, g a = a) →
      ∃ τ : ℂ ≃+* ℂ, (∀ t ∈ s, τ t = t) ∧ ∀ c, τ (algebraMap L ℂ c) = algebraMap L ℂ (g c) := by
  classical
  haveI : Countable (MvPolynomial s L) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  let a := (aeval (R:=L) (Subtype.val : s → ℂ)).toRingHom
  obtain ⟨F,hF⟩ := IsNoetherian.noetherian (RingHom.ker a)
  refine ⟨F.biUnion coeffs,fun g hg => ?_⟩
  let e := mapEquiv s g
  have he (p) (hp : p ∈ F) : e p = p := by
    ext i
    rw [show e p = map g.toRingHom p from rfl,coeff_map]
    by_cases h : p.coeff i = 0
    · rw [h,map_zero]
    exact hg _ (Finset.mem_biUnion.mpr ⟨p,hp,coeff_mem_coeffs i h⟩)
  have hin (f : MvPolynomial s L ≃+* MvPolynomial s L) (hf : ∀ p ∈ F, f p = p) :
      RingHom.ker a ≤ RingHom.ker (a.comp f.toRingHom) := by
    rw [← hF,Submodule.span_le]
    intro p hp
    change a (f p) = 0
    rw [hf p hp]
    exact (show p ∈ RingHom.ker a from hF ▸ Submodule.subset_span hp)
  have hk : RingHom.ker a = RingHom.ker (a.comp e.toRingHom) := by
    refine le_antisymm (hin e he) (fun p hp => ?_)
    have hh := hin e.symm (fun q hq => e.symm_apply_eq.mpr (he q hq).symm) (show e p ∈ RingHom.ker a from hp)
    change a (e.symm (e p)) = 0 at hh
    rwa [e.symm_apply_apply] at hh
  obtain ⟨τ,hτ⟩ := conjugate_homs a (a.comp e.toRingHom) hk
  refine ⟨τ,fun t ht => ?_,fun c => ?_⟩
  · simpa [a,e] using hτ (X (⟨t,ht⟩ : s))
  · simpa [a,e] using hτ (C c)

/-- Fixing finitely many algebraic parameters allows an alternative lift fixing the tuple. -/
theorem relative_tuple (K : IntermediateField ℚ ℂ) [Countable K] (s : Finset ℂ) :
    ∃ A : Finset ℂ, (∀ a ∈ A, IsAlgebraic K a) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ t : K, σ t.val = t.val) → (∀ a ∈ A, σ a = a) →
        ∃ τ : ℂ ≃+* ℂ, (∀ t ∈ s, τ t = t) ∧ ∀ c : algebraicClosure K ℂ, τ c.val = σ c.val := by
  classical
  let L := algebraicClosure K ℂ
  haveI : Countable L := ((Algebraic.countable K ℂ).mono
    (show (L : Set ℂ) ⊆ {x | IsAlgebraic K x} from fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  haveI : IsAlgClosure K L := algebraicClosure.isAlgClosure K ℂ
  obtain ⟨A,hA⟩ := tuple_lift L s
  refine ⟨A.image Subtype.val,?_,fun σ hK h => ?_⟩
  · rintro _ ha
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem_algebraicClosure_iff.mp a.property
  let e : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f:=σ) hK
  let g := (e.restrictNormal L).toRingEquiv
  have hg (c : L) : (g c).val = σ c.val := e.restrictNormal_commutes L c
  obtain ⟨τ,hτ,hg'⟩ := hA g (fun c hc => Subtype.ext ((hg c).trans (h _ (Finset.mem_image_of_mem _ hc))))
  exact ⟨τ,hτ,fun c => (hg' c).trans (hg c)⟩

end
end ZilberPink
