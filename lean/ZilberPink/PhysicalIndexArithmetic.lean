import ZilberPink.PhysicalIndexComparison
import ZilberPink.GaugeCorrectionVector
import ZilberPink.PlaneComparisonPresentation
import ZilberPink.PlaneConjugateRegular

/-!
# Arithmetic descent under the positive residue index criterion

For the vector connection one needs irreducible complex
monodromy and a positive index. In an adapted splitting
with degrees strictly separating different filtration
levels, the comparison respects the filtration. For
the moving variation the Lie operation then descends too.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag LogDegree FilteredLine AffineLine PlaneVariation
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {a d : Fin r → ℤ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (C : Realization V A) {z : Space P}

def Separated (a d : Fin r → ℤ) : Prop := ∀ i j, a i < a j → d i < d j

include C in
theorem vector_conjugate (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (hn : NormalSplit P A d) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (h : Positive P A d) (hs : Separated a d) (σ : ArithmeticAut) :
    VectorIso P a A (conjugate σ A) := by
  obtain ⟨F,hF,hk⟩ := comparison_conjugate C hi hn hp h σ
  obtain ⟨Q,hQ,hg⟩ := hn.comparison_bound (hn.conjugate hp σ) hF
  refine ⟨F,hF,hk,fun t ht i j hij => ?_⟩
  have he : Q i j = 0 := by
    by_contra hd
    have := hg i j hd
    have := hs i j hij
    omega
  rw [← hQ t ht]
  exact congrArg (Polynomial.eval t) he |>.trans Polynomial.eval_zero

include C in
theorem arithmetic_vector (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (hn : NormalSplit P A d) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (h : Positive P A d) (hs : Separated a d) :
    ∃ (B : ℂ → Mat r) (E : Realization V B), ArithmeticRegular P B ∧ LogarithmicEnds P B ∧
      (∀ x p, C.filtration x p = step a 1 p → E.filtration x p = step a 1 p) := by
  let U : FilteredLine.Data r := fun _ => A
  have hl := hn.fitted.logarithmicEnds
  have hU : RationalInParameter P U := fun _ => C.regular_of_logarithmicEnds hl
  have ha : ArithmeticModel P a (vectorData U) := by
    apply (arithmeticModel_iff_invariant hp hU.vectorData).mpr
    intro σ
    rw [← vectorData_act]
    have hv := vector_conjugate C hi hn hp h hs σ
    exact hv.vectorData (A := U) (B := act U σ) hl (hn.conjugate hp σ).fitted.logarithmicEnds
  obtain ⟨T,ht,hT⟩ := ha
  have hh := hT.logarithmic hl
  obtain ⟨F,G,hf,hg,he⟩ := hT
  have hF (t) (hz : t ∉ P) : (F t).det ≠ 0 := det_ne_zero_of_right_inverse (he t hz).2
  refine ⟨T none,reframe (A := vectorData U) C hf hF,ht none,hh,fun x p hL => ?_⟩
  have hk := reframe_filtration (A := vectorData U) C hf hF x p
  exact hk.trans ((congrArg (Set.image (F (coord x)).mulVec) hL).trans
    (hf.steps hg (coord_notMem x) (he _ (coord_notMem x)).2 p))

include C in
theorem arithmetic_connection (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (hn : NormalSplit P A d) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (h : Positive P A d) :
    ∃ B, ArithmeticRegular P B ∧ Nonempty (Realization V B) := by
  obtain ⟨B,E,hB,_⟩ := arithmetic_vector C hi hn hp h (a := fun _ => 0) (fun _ _ he => (lt_irrefl _ he).elim)
  exact ⟨B,hB,⟨E⟩⟩

variable (D : V.MonodromySplit (smooth P) z)

theorem arithmetic_presentation {U : FilteredLine.Data D.s} {a d : Fin D.s → ℤ} (hu : Presents D a U)
    (hi : Scott.Irreducible (D.moving.variation.piMatrices ((model P).point z)))
    (hn : NormalSplit P (U none) d) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (h : Positive P (U none) d) (hs : Separated a d) :
    ∃ T, Presents D a T ∧ Defined P T := by
  rw [hu.exists_iff_model,arithmeticModel_iff_invariant hp hu.1]
  exact fun σ => (hu.iso_iff_vector hp σ).mpr (vector_conjugate hu.2.2.choose hi hn hp h hs σ)

theorem arithmetic_moving (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting)
    (hi : Scott.Irreducible (D.moving.variation.piMatrices ((model P).point z)))
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (h : Positive P (Global.connection F.frame) F.degree)
    (ha : Global.Adapted F.frame) (hs : Separated D.moving.variation.label F.degree) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  arithmetic_presentation D (presents_operationData D F.frame ha) hi (normalSplit_of_splitting F) hp h hs

end
end ZilberPink.Fuchsian.Physical
