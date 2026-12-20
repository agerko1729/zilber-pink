import ZilberPink.LineJetGerm
import ZilberPink.LineJetMove
import ZilberPink.DiskGaugeOne

/-! At an algebraic ordinary point with trivial germ automorphisms, the
joint scalar criterion is necessary and sufficient for arithmetic descent. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates Filter Matrix LineJet DiskFlow
open scoped Topology Matrix Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {x : ℂ} {A : Data r} {a : Fin r → ℤ}

theorem Defined.jointRatios (h : Defined P A) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) : JointRatios a A x := by
  obtain ⟨F⟩ := exists_flow h.regular hx
  refine ⟨F,1,by simp,Flow.ratios_iff.mpr fun σ => ?_⟩
  have hk (i t) (ht : t ∉ P) : A i t = act A σ i t := by
    simpa only [act,conjugate,σ.apply_symm_apply] using
      (h i).equivariant hp σ _ (off_arithmetic hp σ.symm ht)
  let G : Flow (act A σ) x := ⟨F.U,F.initial,by
    filter_upwards [F.equation,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht hn
    simpa only [Fundamental,← hk none t hn] using ht⟩
  have he : ∀ t, OrbitDescent.conjugate σ (F.configuration a 1 t) = F.configuration a 1 t := by
    have hm : (1 : Mat r).map σ = 1 := by ext; simp [one_apply]
    rintro (_|_|⟨j,l⟩)
    · change OrbitDescent.conjugate σ (formTensor (1 : Mat r)) = formTensor 1
      rw [form_conjugate,hm]
    · change OrbitDescent.conjugate σ (operationTensor A x 1) = operationTensor A x 1
      rw [operation_conjugate σ _ hq,hm]
      unfold operationTensor bracket
      simp only [← hk _ x hx]
    exact F.flagTensor_conjugate a G (F.ode σ G h.regular hp hx hq) j l
  exact ⟨1,by simp,fun t => by rw [he]; exact OrbitDescent.lineMoves_one _⟩

theorem ArithmeticModel.jointRatios (h : ArithmeticModel P a A) (ha : RationalInParameter P A)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    JointRatios a A x := by
  obtain ⟨B,hb,hi⟩ := h
  obtain ⟨M,hM⟩ := hi.symm.germ hx
  obtain ⟨F⟩ := exists_flow ha hx
  exact (hb.jointRatios hp hx hq).of_germ hM F

open AffineLine
variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
    {b : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.arithmetic_iff_jointRatios (h : Presents D b U)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (hr : RigidAt b U x) :
    (∃ W, Presents D b W ∧ Defined P W) ↔ JointRatios b U x := by
  constructor
  · intro hw
    exact (h.exists_iff_model.mp hw).jointRatios h.1 hp hx hq
  intro hs
  obtain ⟨σ,hσ⟩ := h.1.exists_independent
  exact (h.one_germ_iff hp hx hr hσ).mpr (h.germ_of_jointRatios hp hx hq hs σ)

end
end ZilberPink.Fuchsian.FilteredLine
