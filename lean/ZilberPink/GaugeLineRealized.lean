import ZilberPink.GaugeLineCriterion
import ZilberPink.GaugeLineTransport

/-!
# An arithmetic model gives a frame on the original moving variation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineLine
variable {P : Finset ℂ} {n : ℕ} {V : Variation (model P) n} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {b : Fin D.s → ℤ} {U T : Data D.s}

theorem Defined.regular {r : ℕ} {A : Data r} (h : Defined P A) : RationalInParameter P A := by
  intro i
  obtain ⟨k,q,_,hq⟩ := h i
  exact ⟨k,q,hq⟩

theorem Presents.change (h : Presents D b U) (k : Iso P b U T) (hr : RationalInParameter P T) :
    Presents D b T := by
  obtain ⟨_,hl,H,hf,hb⟩ := h
  refine ⟨hr,k.logarithmic hl,?_⟩
  obtain ⟨F,G,h₁,h₂,hi⟩ := k
  have hd (w) (hw : w ∉ P) : (F w).det ≠ 0 := Matrix.det_ne_zero_of_right_inverse (hi w hw).2
  refine ⟨reframe H h₁ hd,fun x p => ?_,fun x u v => ?_⟩
  · rw [reframe_filtration,hf,h₁.steps h₂ (coord_notMem x) (hi _ (coord_notMem x)).2 p]
  have hs : Surjective (F (coord x)).mulVec := fun w =>
    ⟨(G (coord x)).mulVec w,by rw [Matrix.mulVec_mulVec,(hi _ (coord_notMem x)).2,Matrix.one_mulVec]⟩
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  rw [reframe_bracket,hb,h₁.preserves _ (coord_notMem x)]

theorem Presents.iso (h : Presents D b U) (k : Presents D b T) : Iso P b U T :=
  h.source.iso k.source rfl

theorem Presents.exists_iff_model (h : Presents D b U) :
    (∃ T, Presents D b T ∧ Defined P T) ↔ ArithmeticModel P b U := by
  constructor
  · rintro ⟨T,hT,hb⟩
    exact ⟨T,hb,h.iso hT⟩
  rintro ⟨T,hT,hk⟩
  exact ⟨T,h.change hk hT.regular,hT⟩

/-- The left side is a simultaneous arithmetic realization of the
original system. On the right the source may depend on the automorphism. -/
theorem Presents.arithmetic_iff (h : Presents D b U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ T, Presents D b T ∧ Defined P T) ↔ ∀ σ, HasSource z b (act U σ) :=
  h.exists_iff_model.trans (h.model_iff hp)

theorem moving_arithmetic_iff (D : V.MonodromySplit (smooth P) z) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ T, Presents D D.moving.variation.label T ∧ Defined P T) ↔
    ∀ U, Presents D D.moving.variation.label U → ∀ σ, HasSource z D.moving.variation.label (act U σ) := by
  constructor
  · exact fun h _ hU => (hU.arithmetic_iff hp).mp h
  intro h
  obtain ⟨U,hU⟩ := exists_presentation D
  exact (hU.arithmetic_iff hp).mpr (h U hU)

end FilteredLine
end
end ZilberPink.Fuchsian
