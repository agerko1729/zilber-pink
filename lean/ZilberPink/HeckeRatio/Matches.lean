import ZilberPink.HeckeRatio.AtInfinity
import ZilberPink.HeckeRatio.Absorption
import ZilberPink.HeckeRatio.FinitePlaces

/-!
# Height of a modular match on a plane curve

The two pure terms of highest total degree must be nonzero and
the equation must not vanish identically on the diagonal. No irreducibility
or field of definition is assumed. Specialization preserves all
algebraic pairs satisfying the original equation.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open MvPolynomial Precision.LineApprox ConjugateCount IncidenceCount
noncomputable section

private theorem shifted_subpower (F : MvPolynomial (Fin 2) Coeff) {d : ℕ} (h : TwoExtremes F d) :
    SubpowerMatch (fun x y => aeval ![x-768,y-768] F = 0) := by
  obtain ⟨A,e,hA,ha⟩ := plane_orbit F d h
  intro ε hε
  obtain ⟨B,hB,hb⟩ := plane_height_bound F h.positive h.degree_le h.first h.second h.diagonal ε hε
  refine ⟨A+B,e,by positivity,fun K _ x y N hp hN hm ho => ?_⟩
  let s := x-768
  let t := y-768
  have hs : (s:ℂ)+768 = x := sub_add_cancel _ _
  have ht : (t:ℂ)+768 = y := sub_add_cancel _ _
  have hc : Correspondence N ((s:ℂ)+768) ((t:ℂ)+768) := by rwa [hs,ht]
  let X := ((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hX : 0 ≤ X := by unfold X;positivity
  have hh := ha K s t hN hp hc (hs ▸ ho)
  refine (hb K s t hN hp hc (A*X) (by positivity) hh).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hX)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (by positivity))

/-- For an ordinary algebraic match on the complex plane equation,
the logarithmic Weil height of the first classical invariant is
polynomial in its absolute degree. -/
theorem plane_poly_height (F : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (hx : F.coeff (Finsupp.single 0 d) ≠ 0) (hy : F.coeff (Finsupp.single 1 d) ≠ 0)
    (hn : ∃ v : ℂ, eval ![v,v] F ≠ 0) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y : ℂ, eval ![x,y] F = 0 → IsAlgebraic ℚ x → IsAlgebraic ℚ y →
      relatedJ x y → x ∉ Andre.singular → polyHeight C e x := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hdeg,hcoeff⟩ := shiftPlane_top F hd ht
  obtain ⟨G,hG,hdiag,hpair⟩ := plane_specialize (shiftPlane F) (v-768) (by rwa [shiftPlane_eval])
  have hg : TwoExtremes G d := by
    refine ⟨hd,?_,?_,?_,v-768,hdiag⟩
    · unfold totalDegree
      rw [hG]
      exact hdeg
    · rwa [←mem_support_iff,hG,mem_support_iff,hcoeff]
    rwa [←mem_support_iff,hG,mem_support_iff,hcoeff]
  obtain ⟨C,e,h⟩ := (shifted_subpower G hg).first (plane_field G hg.degree_le hg.second)
  refine ⟨C,e,fun x y he ha hb => h x y ?_ ha⟩
  refine hpair _ ?_ (by rwa [shiftPlane_eval])
  have hc : IsAlgebraic ℚ (768:ℂ) :=
    mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).natCast_mem 768)
  intro i
  fin_cases i
  · exact ha.sub hc
  exact hb.sub hc

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

namespace ZilberPink.IncidenceCount

open MvPolynomial Legendre.CM.Node.HeckeTarget
noncomputable section

/-- A relation contained in the zero locus of a plane equation whose top homogeneous
part contains both pure powers and whose zero locus does not
contain the diagonal. -/
def Plane.PurePowers (R : ℂ → ℂ → Prop) : Prop :=
  ∃ (F : MvPolynomial (Fin 2) ℂ) (d : ℕ), 0 < d ∧ F.totalDegree ≤ d ∧
    F.coeff (Finsupp.single 0 d) ≠ 0 ∧ F.coeff (Finsupp.single 1 d) ≠ 0 ∧
    (∃ v : ℂ, eval ![v,v] F ≠ 0) ∧ ∀ x y, R x y → eval ![x,y] F = 0

theorem Plane.PurePowers.matched {R : ℂ → ℂ → Prop} (h : Plane.PurePowers R) :
    MatchedHeight R := by
  obtain ⟨F,d,hd,ht,hx,hy,hn,h⟩ := h
  obtain ⟨C,e,hC⟩ := plane_poly_height F hd ht hx hy hn
  exact ⟨C,e,∅,Set.finite_empty,fun x y he _ ha hb hr ho => .inl (hC x y (h x y he) ha hb hr ho)⟩

/-- A height gap or a pure-power equation on one tested pair
suffices, independently for each active triple and pair of pairs. -/
theorem MatchedHeight.Tests.of_equations {B I : Type} {v : B → I → ℂ} {A : Set B}
    (h : HeightGap.Covers v A (fun i j =>
      HeightGap.On (HeightGap.Values v A i j) ∨ Plane.PurePowers (HeightGap.Values v A i j))) :
    MatchedHeight.Tests v A :=
  h.mono (fun _ _ _ _ _ h => h.elim HeightGap.On.matched Plane.PurePowers.matched)

end
end ZilberPink.IncidenceCount
