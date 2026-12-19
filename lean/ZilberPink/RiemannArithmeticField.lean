import ZilberPink.RiemannArithmeticLoops
import ZilberPink.AALDescent
import ZilberPink.RiemannModelPoints

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace Model
open PrimeChart ArithmeticProjection
variable {M : Model P n}

theorem IsArithmetic.layer (h : M.IsArithmetic) {z : punctured P} (hz : IsAlgebraic ℚ z.val)
    (u : M.layer z) (i : Fin (n+1)) : IsAlgebraic ℚ (M.F.pos u.val i) := by
  apply algebraic_of_finite_orbit
  refine (finite_range (fun v : M.layer z => M.F.pos v.val i)).subset ?_
  rintro _ ⟨σ,rfl⟩
  obtain ⟨v,hv⟩ := h σ u.val
  have he : M.π v = z := by
    apply Subtype.ext
    have ht := congrFun hv 0
    change (M.π v).val = σ (M.π u.val).val at ht
    rwa [u.property,σ.fix hz] at ht
  exact ⟨⟨v,he⟩,congrFun hv i⟩

variable [ConnectedSpace M.Ω]

theorem IsArithmetic.equations (h : M.IsArithmetic) :
    ∃ F : Finset (Pol (n+1)), (∀ p ∈ F, Algebraic p) ∧
      ∀ v, v ∈ range M.F.pos ↔ v 0 ∈ punctured P ∧ ∀ p ∈ F, MvPolynomial.eval v p = 0 := by
  let S := range M.F.pos
  have hs : Invariant S := by rintro σ _ ⟨u,rfl⟩; exact h σ u
  let T := {p : Pol (n+1) | Algebraic p ∧ ∀ v ∈ S, MvPolynomial.eval v p = 0}
  obtain ⟨F,hF,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp
    (show (Ideal.span T).FG from IsNoetherian.noetherian _)
  refine ⟨F,fun _ hp => (hF hp).1,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(M.π u).property,fun _ hp => (hF hp).2 _ (mem_range_self u)⟩
  rintro ⟨hu,hv⟩
  have hk : T ⊆ RingHom.ker (MvPolynomial.eval v) := by
    rw [← Submodule.span_le,hspan,Submodule.span_le]
    exact hv
  have he : v ∈ M.F.affine := by
    refine ⟨fun p hp => ?_,(Energy.Characters.Equation.System.cut_ne_zero v).mpr hu⟩
    by_contra! hn
    obtain ⟨q,hq,hq',hneq⟩ := hs.separator hp hn
    exact hneq (hk ⟨hq,hq'⟩)
  exact M.F.realized ⟨v,he⟩

theorem IsArithmetic.finite_definition (h : M.IsArithmetic) {z : punctured P} (hz : IsAlgebraic ℚ z.val) :
    ∃ D : Finset ℂ, (∀ a ∈ D, IsAlgebraic ℚ a) ∧
      ∀ (σ : ℂ ≃+* ℂ), (∀ v, v ∈ P ↔ σ v ∈ P) → (∀ a ∈ D, σ a = a) →
        ∃ e : M.Conjugate σ M, ∀ x : M.layer z, e.map x.val = x.val := by
  classical
  obtain ⟨F,hF,he⟩ := h.equations
  let E := F.biUnion fun p => p.support.image p.coeff
  let B := range (fun u : M.layer z × Fin (n+1) => M.F.pos u.1.val u.2)
  have hB : B.Finite := finite_range _
  refine ⟨E ∪ hB.toFinset,?_,fun σ hs ht => ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hF p hp i
    obtain ⟨⟨x,i⟩,rfl⟩ := hB.mem_toFinset.mp ha
    exact h.layer hz x i
  have hp (p : Pol (n+1)) (hf : p ∈ F) : p.map σ.toRingHom = p := by
    apply MvPolynomial.ext
    intro i
    rw [MvPolynomial.coeff_map]
    by_cases hi : i ∈ p.support
    · exact ht _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hf,Finset.mem_image_of_mem _ hi⟩))
    simp [MvPolynomial.notMem_support_iff.mp hi]
  have hi (v) : σ ∘ v ∈ range M.F.pos ↔ v ∈ range M.F.pos := by
    rw [he,he]
    refine and_congr (hs _).not.symm (forall₂_congr fun p hf => ?_)
    have hh := MvPolynomial.map_eval σ.toRingHom v p
    rw [hp p hf] at hh
    change MvPolynomial.eval (σ.toRingHom ∘ v) p = 0 ↔ _
    rw [← hh,map_eq_zero]
  have k : M.Conjugate σ M := by
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩; exact (hi v).mpr hv
    intro v hv
    have hh : σ ∘ (σ.symm ∘ v) = v := funext fun _ => σ.apply_symm_apply _
    exact ⟨_,(hi _).mp (hh.symm ▸ hv),hh⟩
  refine ⟨k,fun x => M.F.pos_inj ?_⟩
  rw [k.pos]
  exact funext fun i => ht _ (Finset.mem_union_right _ (hB.mem_toFinset.mpr ⟨(x,i),rfl⟩))

end Model

end
end ZilberPink.RiemannCover
