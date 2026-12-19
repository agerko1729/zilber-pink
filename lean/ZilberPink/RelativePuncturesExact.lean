import ZilberPink.RelativePuncturesAllCenters
import ZilberPink.RelativePuncturesParameters
import ZilberPink.RelativePuncturesNormalize
import ZilberPink.CoverLoopExact

/-!
# Exactness of loops for a relative principal open

One nonzero polynomial over the algebraic numbers suffices
for all open subsets of its parameter complement. A relative
shear and vertical rescaling identify the family with the
complement of a monic polynomial.
-/

namespace ZilberPink.PathCover

open Coordinates PolynomialOpen MvPolynomial PrimeChart.ArithmeticProjection

noncomputable section

variable {d e k : ℕ}

private theorem exact_zero (p : Poly (d+0)) (U : Set (Vec d)) (h : U ⊆ {x | eval x p ≠ 0}) :
    LoopExact (relativeProj (e := 0) p U) := by
  let E : relativeOpen (e := 0) p U ≃ₜ U := (Homeomorph.refl (Vec d)).subtype (fun x => by
    change x ∈ U ∧ eval x p ≠ 0 ↔ x ∈ U
    exact ⟨And.left,fun hx => ⟨hx,h hx⟩⟩)
  have hi : LoopExact (ContinuousMap.id U) := fun x γ hγ => ⟨Path.refl x,fun _ => rfl,hγ.symm⟩
  exact hi.of_homeomorph E (Homeomorph.refl U) (fun _ => rfl)

private theorem exact_rotate {p : Poly (d+(k+1))} (U : Set (Vec d)) (v : Vec (k+1)) (hv : v 0 ≠ 0)
    (h : LoopExact (tubeProj U (rotated v p))) : LoopExact (relativeProj p U) := by
  let E : tube U (rotated v p) ≃ₜ relativeOpen p U := (rotate v hv).subtype (fun x => by
    change HodgeSum.left (Fin.tail x) ∈ U ∧ (rotated v p).eval₂ (eval (Fin.tail x)) (x 0) ≠ 0 ↔
      HodgeSum.left (rotate v hv x) ∈ U ∧ eval (rotate v hv x) p ≠ 0
    rw [left_rotate,eval_rotated v hv,Fin.cons_self_tail])
  refine h.of_homeomorph E.symm (Homeomorph.refl U) ?_
  intro y
  obtain ⟨x,rfl⟩ := E.surjective y
  rw [E.symm_apply_apply]
  exact Subtype.ext (left_rotate v hv x.val).symm

theorem exists_relative_exact (p : MvPolynomial (Fin (d+e)) ℂ) (hp : p ≠ 0) (ha : Algebraic p) :
    ∃ h : MvPolynomial (Fin d) ℂ, h ≠ 0 ∧ Algebraic h ∧
      ∀ U : Set (Vec d), IsOpen U → U ⊆ {x | eval x h ≠ 0} → LoopExact (relativeProj p U) := by
  cases e with
  | zero => exact ⟨p,hp,ha,fun U _ hu => exact_zero p U hu⟩
  | succ k =>
    obtain ⟨v,hva,hv,hg,hl⟩ := exists_rotate hp
    let g := rotated v p
    obtain ⟨h,hn,hh,hpar⟩ := exists_parameter_equation hg (covariant_rotated hv hva ha) hl
    refine ⟨h,hn,hh,fun U ho hu => exact_rotate U v hv ?_⟩
    have hlead (x : Vec (d+k)) (hx : x ∈ base U k) : eval x g.leadingCoeff ≠ 0 := by
      rw [← append_left_right x]
      exact (hpar _ (hu hx)).1 _
    have ht := exact_tube (Polynomial.monic_integralNormalization hg) ho (fun x hx => (hpar x (hu hx)).2)
    exact ht.of_homeomorph (normalizeTube hlead) (Homeomorph.refl U) (fun _ => rfl)

end
end ZilberPink.PathCover
