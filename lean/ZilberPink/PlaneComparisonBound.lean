import ZilberPink.PlaneComparisonInfinity

/-!
# Uniform bounds for global horizontal comparisons with a conjugate

Single-valued horizontal matrices extend through finite
normalized logarithmic poles. At infinity the two splitting
profiles give an entrywise polynomial degree bound.
-/

namespace ZilberPink.Coordinates

open Matrix Filter PlaneVariation Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A B F : ℂ → Mat r} {a b : Fin r → ℤ}

namespace LogDegree.NormalSplit

theorem comparison_entire (hA : NormalSplit P A a) (hB : NormalSplit P B b) (h : Horizontal P A B F)
    (i j : Fin r) : ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z ∉ P, g z = F z i j := by
  have hr := h.regular_of_logarithmicEnds hA.fitted.logarithmicEnds hB.fitted.logarithmicEnds
  apply exists_entire
  intro z
  by_cases hz : z ∈ P
  · obtain ⟨G,hg,he⟩ := removable_horizontal (hA.finite z hz) (hB.finite z hz)
      ((eventually_off P z).mono fun w hw => h w hw) (hr.mero z)
    refine ⟨fun t => G t i j,analytic_entry hg i j,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht hp
    rw [ht (show t ≠ z from fun hu => hp (hu.symm ▸ hz))]
  exact ⟨_,analytic_entry (h.analytic z hz) i j,Eventually.of_forall fun _ _ => rfl⟩

theorem comparison_bound (hA : NormalSplit P A a) (hB : NormalSplit P B b) (h : Horizontal P A B F) :
    ∃ Q : Matrix (Fin r) (Fin r) (Polynomial ℂ), (∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = F z) ∧
      ∀ i j, Q i j ≠ 0 → ((Q i j).natDegree:ℤ) ≤ b i - a j := by
  obtain ⟨H,hH,he⟩ := hA.comparison_leading hB h
  have hk (i j : Fin r) : ∃ q : Polynomial ℂ, (∀ z ∉ P, q.eval z = F z i j) ∧
      (q ≠ 0 → (q.natDegree:ℤ) ≤ b i - a j) := by
    obtain ⟨g,hg,hf⟩ := hA.comparison_entire hB h i j
    have ht : Leading g (a j - b i) (fun t => H t i j) := by
      filter_upwards [he i j,eventually_off_inv P] with t ht hp
      exact (hf _ hp).trans ht
    obtain ⟨q,rfl,hd⟩ := ht.polynomial hg (analytic_entry hH i j)
    exact ⟨q,hf,by simpa only [neg_sub] using hd⟩
  choose Q hQ hd using hk
  exact ⟨Q,fun z hz => Matrix.ext fun i j => hQ i j z hz,hd⟩

end LogDegree.NormalSplit

namespace PlaneVariation.Global

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

theorem split_horizontal_conjugate (D : (V.planeAtlas hf).Splitting)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut)
    (h : Horizontal P (connection D.frame) (conjugate σ (connection D.frame)) F) :
    ∃ Q : Matrix (Fin r) (Fin r) (Polynomial ℂ), (∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = F z) ∧
      ∀ i j, Q i j ≠ 0 → ((Q i j).natDegree:ℤ) ≤ D.degree i - D.degree j := by
  have ha := LogDegree.normalSplit_of_splitting D
  exact ha.comparison_bound (ha.conjugate hp σ) h

theorem bounded_horizontal_conjugate (D : (V.planeAtlas hf).Splitting)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut)
    (h : Horizontal P (connection D.frame) (conjugate σ (connection D.frame)) F) :
    ∃ Q : Matrix (Fin r) (Fin r) (Polynomial ℂ), (∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = F z) ∧
      ∀ i j, (Q i j).natDegree ≤ 2*r*(3*P.card+2) := by
  obtain ⟨Q,hQ,hd⟩ := split_horizontal_conjugate D hp σ h
  refine ⟨Q,hQ,fun i j => ?_⟩
  by_cases hn : Q i j = 0
  · simp [hn]
  have hi := (abs_le.mp (degree_bound D i)).2
  have hj := (abs_le.mp (degree_bound D j)).1
  have hb : ((Q i j).natDegree:ℤ) ≤ 2*(r:ℤ)*(3*P.card+2) := by linarith only [hi,hj,hd i j hn]
  exact_mod_cast hb

end PlaneVariation.Global
end
end ZilberPink.Coordinates
