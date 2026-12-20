import ZilberPink.LineJetRational

/-! Conjugate Taylor derivatives in the horizontal frames normalized at an algebraic center. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet.Flow

open Coordinates DiskFlow OrbitDescent.Jet Filter Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x : ℂ} {A B : FilteredLine.Data r} (F : Flow A x)

theorem analytic_state (i) : AnalyticAt ℂ (fun t => F.state t i) 0 := by
  rcases i with _|⟨(_|_),i,j⟩
  · exact analyticAt_const.add analyticAt_id
  · exact analytic_entry F.analytic_reverse i j
  exact analytic_entry F.analytic i j

theorem direct_eq : ∀ᶠ t in 𝓝 0, Fundamental (fun z => A none (x+z)) F.direct t := by
  filter_upwards [(translate x).eventually F.equation] with t ht
  refine ⟨ht.1,?_⟩
  exact (ht.2.scomp t ((hasDerivAt_id' t).const_add x)).congr_deriv (one_smul _ _)

theorem reverse_eq : ∀ᶠ t in 𝓝 0, HasDerivAt F.reverse (-(F.reverse t * A none (x+t))) t := by
  filter_upwards [F.direct_eq] with t ht
  apply (inverse_derivative ht.2 ht.1).congr_deriv
  simp only [reverse,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1),mul_one,neg_mul]

variable (G : Flow B x) (σ : ArithmeticAut)

theorem direct_pair (i j) : F.Pair G σ (fun t => F.direct t i j) (fun t => G.direct t i j) :=
  RationalPair.coord (some (true,i,j))

theorem reverse_pair (i j) : F.Pair G σ (fun t => F.reverse t i j) (fun t => G.reverse t i j) :=
  RationalPair.coord (some (false,i,j))

private theorem direct_entry (i j) :
    (fun t => (A none (x+t) * F.direct t) i j) =ᶠ[𝓝 0] deriv (fun t => F.state t (some (true,i,j))) := by
  filter_upwards [F.direct_eq] with t ht
  exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t ht.2).deriv.symm

private theorem reverse_entry (i j) :
    (fun t => -(F.reverse t * A none (x+t)) i j) =ᶠ[𝓝 0] deriv (fun t => F.state t (some (false,i,j))) := by
  filter_upwards [F.reverse_eq] with t ht
  exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t ht).deriv.symm

theorem ode (G : Flow (act A σ) x) (ha : RationalInParameter P A) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) : ConjugateODE σ.toRingEquiv F.state G.state := by
  refine ⟨F.analytic_state,G.analytic_state,?_,?_⟩
  · rintro (_|⟨(_|_),i,j⟩)
    · simpa [state] using σ.fix hq
    all_goals simp only [state,direct_zero,reverse_zero,Matrix.one_apply]; split <;> simp
  rintro (_|⟨(_|_),i,j⟩)
  · have he : deriv (fun t : ℂ => x+t) = fun _ => 1 :=
      funext fun t => ((hasDerivAt_id' t).const_add x).deriv
    change F.Pair G σ (deriv (fun t => x+t)) (deriv (fun t => x+t))
    rw [he]
    simpa only [map_one,Pair] using RationalPair.const (σ := σ.toRingEquiv) (x := F.state) (y := G.state) 1
  · apply RationalPair.congr _ (F.reverse_entry i j) (G.reverse_entry i j)
    exact (RationalPair.sum Finset.univ _ _ fun k _ => RationalPair.mul (F.reverse_pair G σ i k)
      (F.coefficient G ha hp hx σ none k j)).neg
  apply RationalPair.congr _ (F.direct_entry i j) (G.direct_entry i j)
  exact RationalPair.sum Finset.univ _ _ fun k _ => RationalPair.mul (F.coefficient G ha hp hx σ none i k)
    (F.direct_pair G σ k j)

end
end ZilberPink.Fuchsian.FilteredLine.LineJet.Flow
