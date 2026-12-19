import ZilberPink.PunctureTowerBase
import ZilberPink.PunctureTowerPullback
import ZilberPink.RelativePuncturesNormalize

/-!
# Injectivity after refining a relative principal open

The further deleted hypersurface may depend on the fiber
coordinates. At each stage all remaining lines have local
root branches. Iterating gives injectivity for each fiber
of the refined complement.
-/

namespace ZilberPink.PathCover

open Coordinates Set MvPolynomial PolynomialOpen PrimeChart.ArithmeticProjection

variable {d k e : ℕ}

def principal (p : Poly k) : Set (Vec k) := {x | eval x p ≠ 0}

def principalParam (p : Poly (d+e)) (x : principal p) : Vec d := HodgeSum.left x.val

private theorem injective_empty_block (p : Poly (d+0)) : FiberInjective (principalParam (e := 0) p) := by
  intro b x γ _
  have he : γ = Path.refl x := by
    apply Path.ext
    funext t
    exact Subtype.ext (Subtype.ext ((γ t).property.trans x.property.symm))
  rw [he]
  rfl

private theorem injective_rotate {p s : Poly (d+(k+1))} {q : Poly (d+k)} (v : Vec (k+1)) (hv : v 0 ≠ 0)
    (he : ∀ y, eval y s = eval y p * eval (Fin.tail ((rotate (d := d) (k := k) v hv).symm y)) q)
    (hi : FiberInjective (fun y : tube (k := 0) (principal q) (rotated (d := d) (k := k) v p) =>
      (HodgeSum.left (Fin.tail y.val) : Vec d))) : FiberInjective (principalParam (d := d) s) := by
  let E : tube (k := 0) (principal q) (rotated (d := d) (k := k) v p) ≃ₜ principal s := (rotate (d := d) (k := k) v hv).subtype (fun x => by
    change eval (Fin.tail x) q ≠ 0 ∧ (rotated (d := d) (k := k) v p).eval₂ (eval (Fin.tail x)) (x 0) ≠ 0 ↔
      eval (rotate (d := d) (k := k) v hv x) s ≠ 0
    rw [he,Homeomorph.symm_apply_apply,mul_ne_zero_iff,eval_rotated v hv,Fin.cons_self_tail,and_comm])
  refine hi.homeo E.symm ?_
  intro y
  obtain ⟨x,rfl⟩ := E.surjective y
  rw [E.symm_apply_apply]
  exact (left_rotate (d := d) (k := k) v hv x.val).symm

theorem exists_fiberInjective (p : Poly (d+e)) (hp : p ≠ 0) (ha : Algebraic p) :
    ∃ q : Poly (d+e), q ≠ 0 ∧ Algebraic q ∧ principal q ⊆ principal p ∧ FiberInjective (principalParam (d := d) q) := by
  induction e with
  | zero => exact ⟨p,hp,ha,Subset.rfl,injective_empty_block p⟩
  | succ k ih =>
    obtain ⟨v,hva,hv,hg,_⟩ := exists_rotate hp
    let g := rotated (d := d) (k := k) v p
    obtain ⟨u,hu,ha',h₀⟩ := exists_arithmetic_good_equation hg (covariant_rotated hv hva ha)
    obtain ⟨q,hq,hqa,hqu,hi⟩ := ih u hu ha'
    obtain ⟨s,hs,hsa,he⟩ := exists_refined_equation v hv hp ha hva hq hqa
    refine ⟨s,hs,hsa,?_,injective_rotate (d := d) (k := k) v hv he ?_⟩
    · intro y hy
      exact left_ne_zero_of_mul ((he y) ▸ (show eval y s ≠ 0 from hy))
    let U := principal q
    have hlead (x : Vec (d+k)) (hx : x ∈ base U 0) : eval x g.leadingCoeff ≠ 0 := (h₀ x (hqu hx)).1
    have hgood : U ⊆ good g.integralNormalization := fun x hx => (h₀ x (hqu hx)).2
    have ht := fiberInjective_tube (Polynomial.monic_integralNormalization hg) hgood
      (HodgeSum.left : Vec (d+k) → Vec d) hi
    exact ht.homeo (normalizeTube (d := d+k) (k := 0) (g := g) (U := U) hlead) (fun _ => rfl)

theorem exists_relative_injective (p : Poly (d+e)) (hp : p ≠ 0) (ha : Algebraic p) :
    ∃ q : Poly (d+e), q ≠ 0 ∧ Algebraic q ∧ (∀ t, eval t q ≠ 0 → eval t p ≠ 0) ∧
      ∀ b : Vec d, ∀ x : {z : {z : Vec (d+e) // eval z q ≠ 0} // HodgeSum.left z.val = b},
        Function.Injective (FundamentalGroup.map (fiberIncl (principalParam q) b) x) := by
  obtain ⟨q,hq,ha,he,hi⟩ := exists_fiberInjective p hp ha
  exact ⟨q,hq,ha,fun _ h => he h,fun b x => reflectsAt_iff.mp (hi b x)⟩

end ZilberPink.PathCover
