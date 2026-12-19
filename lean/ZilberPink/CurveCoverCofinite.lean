import ZilberPink.CurveCoverFinite

/-!
# Removing finitely many exceptional projections
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open Filter

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

theorem transcendental_of_generic {z : ℂ} {v : Vec n}
    (hg : ∀ p : MvPolynomial (Fin (n+1)) E, value p z v = 0 → Vanishes V p)
    (hi : {z | (V z).Nonempty}.Infinite) : Transcendental E z := by
  rintro ⟨q,hq,hz⟩
  let p : MvPolynomial (Fin (n+1)) E := q.eval₂ MvPolynomial.C (MvPolynomial.X 0)
  have he (t : ℂ) (x : Vec n) : value p t x = (view q).eval t := by
    let τ := MvPolynomial.eval₂Hom (algebraMap E ℂ) (Fin.cons t x)
    have hτ : τ.comp MvPolynomial.C = algebraMap E ℂ := by ext; simp [τ]
    change τ (q.eval₂ _ _) = _
    rw [hom_eval₂,hτ,view,eval_map]
    simp [τ]
  have hv : Vanishes V p := hg p (by rw [he,view,eval_map]; exact hz)
  have hn : view q ≠ 0 := fun h => hq ((Polynomial.map_eq_zero_iff (algebraMap E ℂ).injective).mp h)
  apply hi
  refine (finite_setOf_isRoot hn).subset ?_
  rintro t ⟨x,hx⟩
  exact (he t x).symm.trans (hv t x hx)

theorem AffineOver.finite_at_transcendental (h : AffineOver E V)
    (hf : ∀ᶠ t in cofinite, (V t).Finite) {z : ℂ} (hz : Transcendental E z) : (V z).Finite := by
  obtain ⟨σ,hσ⟩ := exists_complex_algAut_translate hz
  have he (n : ℕ) : (σ^n) z = z + (n:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,hσ,map_add,map_one,ih,Nat.cast_succ,add_assoc]
  have hi : Function.Injective (fun n : ℕ => z + (n:ℂ)) := fun _ _ h => Nat.cast_injective (add_left_cancel h)
  obtain ⟨k,hk⟩ := (hi.tendsto_cofinite.eventually hf).exists
  let τ := (σ^k).toRingEquiv
  have hi' : Function.Injective (fun x : Vec n => τ ∘ x) :=
    fun _ _ h => funext fun i => τ.injective (congrFun h i)
  refine (hk.preimage hi'.injOn).subset (fun x hx => ?_)
  change τ ∘ x ∈ V (z + (k:ℂ))
  rw [← he k]
  exact h.stable hx τ (σ^k).commutes

theorem AffineOver.presentation_of_cofinite [NumberField E] (h : AffineOver E V)
    (hi : {z | (V z).Nonempty}.Infinite) (hf : ∀ᶠ t in cofinite, (V t).Finite) :
    Nonempty (Presentation E V) :=
  h.presentation_at_generic fun _ _ _ hg => h.finite_at_transcendental hf (transcendental_of_generic hg hi)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
