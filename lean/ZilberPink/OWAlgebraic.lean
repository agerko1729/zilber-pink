import ZilberPink.ArithmeticAutomorphism
import ZilberPink.OWPolynomial
import ZilberPink.OWRatios
import ZilberPink.OWSchur

/-!
# Algebraic proportionality scalars and permutation relations

The scalar hypothesis concerns two entire vectors of alternating
coordinates. It imposes no algebraicity on individual entries.
The two resulting span inclusions use the same automorphism.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {ι α β R S : Type*} {l : ℕ}

def permuted (x : β → (α → ι) → R) (j : β × Equiv.Perm α) : (α → ι) → R :=
  perm j.2 (x j.1)

def AlgebraicRatios (x : β → (α → ι) → ℂ) : Prop :=
  ∀ (l : ℕ) (p q : Fin l → β × Equiv.Perm α) (a : ℂ),
    wedge (permuted x) p ≠ 0 → wedge (permuted x) q = a • wedge (permuted x) p →
      IsAlgebraic ℚ a

theorem algebraicRatios_iff_eval₂ [CommRing R] (f : R →+* ℂ) (y : S → ℂ)
    (z : β → (α → ι) → MvPolynomial S R) :
    AlgebraicRatios (fun j t => MvPolynomial.eval₂ f y (z j t)) ↔
      ∀ (l : ℕ) (p q : Fin l → β × Equiv.Perm α) (a : ℂ),
        (fun t => MvPolynomial.eval₂ f y (wedge (permuted z) p t)) ≠ 0 →
          (fun t => MvPolynomial.eval₂ f y (wedge (permuted z) q t)) =
          a • (fun t => MvPolynomial.eval₂ f y (wedge (permuted z) p t)) → IsAlgebraic ℚ a := by
  simp only [eval₂_wedge]
  rfl

/-- The alternating coordinates can be tested in the original
variables using integer homogeneous polynomials. -/
def permWedgePoly (p : Fin l → β × Equiv.Perm α) (t : Fin l → α → ι) :
    MvPolynomial (β × (α → ι)) ℤ :=
  wedge (permuted fun j i => MvPolynomial.X (j,i)) p t

theorem permWedgePoly_isHomogeneous (p : Fin l → β × Equiv.Perm α) (t : Fin l → α → ι) :
    (permWedgePoly p t).IsHomogeneous l := by
  unfold permWedgePoly
  simpa only [mul_one] using wedge_isHomogeneous
    (permuted fun (j : β) (i : α → ι) => MvPolynomial.X (j,i) (R := ℤ))
    (d := 1) (fun _ _ => MvPolynomial.isHomogeneous_X _ _) p t

theorem eval_permWedgePoly (x : β → (α → ι) → ℂ) (p : Fin l → β × Equiv.Perm α) :
    (fun t => MvPolynomial.eval₂ (Int.castRingHom ℂ) (Function.uncurry x) (permWedgePoly p t)) =
      wedge (permuted x) p := by
  unfold permWedgePoly
  rw [eval₂_wedge]
  simp only [permuted, perm, MvPolynomial.eval₂_X, Function.uncurry_apply_pair]
  rfl

variable [Fintype α] [DecidableEq α] [Fintype ι] [Fintype β] {x : β → (α → ι) → ℂ}

theorem AlgebraicRatios.relations (h : AlgebraicRatios x) (σ : ArithmeticAut)
    (c : β × Equiv.Perm α → ℂ) :
    (∑ j, c j • perm j.2 (x j.1) = 0) ↔ (∑ j, c j • perm j.2 (σ ∘ x j.1) = 0) :=
  relations_iff_of_fixed_ratios σ.toRingEquiv (permuted x)
    (fun l p q a hp hq => σ.fix (h l p q a hp hq)) c

theorem AlgebraicRatios.mem_span_power (h : AlgebraicRatios x) (σ : ArithmeticAut) :
    (fun j => σ ∘ x j) ∈
      Submodule.span ℂ (Set.range fun A : Matrix ι ι ℂ => fun j => (power α A).mulVec (x j)) :=
  mem_span_power_of_relations x _ fun c => (h.relations σ c).mp

theorem AlgebraicRatios.mem_span_conjugate_power (h : AlgebraicRatios x) (σ : ArithmeticAut) :
    x ∈ Submodule.span ℂ
      (Set.range fun A : Matrix ι ι ℂ => fun j => (power α A).mulVec (σ ∘ x j)) :=
  mem_span_power_of_relations _ x fun c => (h.relations σ c).mpr

end

end ZilberPink.OrbitDescent
