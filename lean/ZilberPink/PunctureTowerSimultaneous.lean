import ZilberPink.PunctureTowerInjective
import ZilberPink.RelativePuncturesExact

/-!
# Exactness and a section on the same refinement

An algebraic choice of constant fiber coordinates gives a
section after excluding their specialization zeros on the
parameter base.
-/

namespace ZilberPink.PathCover

open Coordinates Coordinates.ProjectiveModel PolynomialOpen Set MvPolynomial PrimeChart.ArithmeticProjection

noncomputable section

variable {d e : ℕ} {q : Poly (d+e)} (U : Set (Vec d))

private theorem restricted_injective (hi : FiberInjective (principalParam (d := d) q)) :
    FiberInjective (relativeProj q U) := by
  intro b x
  let j : C(relativeOpen q U,principal q) := PolynomialOpen.inclusion (fun _ h => h.2)
  let f := relativeProj q U
  let g := principalParam (d := d) q
  let E : {y : relativeOpen q U // f y = b} ≃ₜ {y : principal q // g y = b.val} :=
    { toFun := fun z => ⟨j z.val,congrArg Subtype.val z.property⟩
      invFun := fun z => ⟨⟨z.val.val,(congrArg (· ∈ U) z.property).mpr b.property,z.val.property⟩,Subtype.ext z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (j.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact ReflectsAt.of_comp (g := j) ((reflectsAt_homeo E x).comp (hi b.val (E x)))

private theorem section_equation (hq : q ≠ 0) (ha : Algebraic q) :
    ∃ (w : Vec e) (t : Poly d), (∀ i, IsAlgebraic ℚ (w i)) ∧ t ≠ 0 ∧ Algebraic t ∧
      ∀ x, eval x t = eval (Fin.append x w) q := by
  obtain ⟨x,hx⟩ := (PrimeChart.frequently_eval_ne hq 0).exists
  obtain ⟨y,hy,hya,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense x) _
    (q.continuous_eval.continuousAt.eventually_ne hx)
  let w := HodgeSum.right y
  have hw (i) : IsAlgebraic ℚ (w i) := hya _
  let t : Poly d := aeval (Fin.append X (C ∘ w)) q
  have he (x : Vec d) : eval x t = eval (Fin.append x w) q := by
    unfold t
    rw [subst_eval]
    have he : (fun i => eval x (Fin.append X (C ∘ w) i)) = Fin.append x w := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [he]
  refine ⟨w,t,hw,?_,?_,he⟩
  · intro h
    apply hy
    rw [← append_left_right y,← he,h,map_zero]
  apply algebraic_of_covariance
  intro σ z
  rw [he,he,← eval_arithmetic σ _ ha]
  have heq : Fin.append (σ ∘ z) w = σ ∘ Fin.append z w := by
    funext i
    induction i using Fin.addCases <;> simp [ArithmeticAut.fix σ (hw _)]
  rw [heq]

theorem exists_relative_split (p : Poly (d+e)) (hp : p ≠ 0) (ha : Algebraic p) :
    ∃ (q : Poly (d+e)) (t : Poly d) (w : Vec e),
      q ≠ 0 ∧ Algebraic q ∧ principal q ⊆ principal p ∧ t ≠ 0 ∧ Algebraic t ∧
      (∀ i, IsAlgebraic ℚ (w i)) ∧ ∀ U : Set (Vec d), IsOpen U → U ⊆ principal t →
        LoopExact (relativeProj q U) ∧ FiberInjective (relativeProj q U) ∧
          ∃ s : C(U,relativeOpen q U), Function.RightInverse s (relativeProj q U) ∧
            ∀ x, (s x).val = Fin.append x.val w := by
  obtain ⟨q,hq,hqa,hqp,hi⟩ := exists_fiberInjective p hp ha
  obtain ⟨a,han,haa,hx⟩ := exists_relative_exact q hq hqa
  obtain ⟨w,b,hw,hbn,hba,hb⟩ := section_equation hq hqa
  refine ⟨q,a*b,w,hq,hqa,hqp,mul_ne_zero han hbn,?_,hw,fun U ho hu => ?_⟩
  · apply algebraic_of_covariance
    intro σ x
    rw [map_mul,map_mul,map_mul,eval_arithmetic σ _ haa,eval_arithmetic σ _ hba]
  have ht (x : Vec d) (hx : x ∈ U) : eval x a ≠ 0 ∧ eval x b ≠ 0 := by
    have h : eval x (a * b) ≠ 0 := hu hx
    rwa [map_mul,mul_ne_zero_iff] at h
  refine ⟨hx U ho (fun x h => (ht x h).1),restricted_injective U hi,?_⟩
  have hg (x : U) : Fin.append x.val w ∈ relativeOpen q U := by
    change HodgeSum.left _ ∈ U ∧ _
    rw [HodgeSum.left_append,← hb]
    exact ⟨x.property,(ht _ x.property).2⟩
  let s : C(U,relativeOpen q U) :=
    ⟨fun x => ⟨_,hg x⟩,((Fin.continuous_append d e).comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩
  exact ⟨s,fun x => Subtype.ext (HodgeSum.left_append _ _),fun _ => rfl⟩

end
end ZilberPink.PathCover
