import ZilberPink.PointWitnessInput

/-!
# One extra integral tensor at an arithmetic point

It suffices for the tensor to cease to be Hodge somewhere in
every classical neighborhood on the input. No upper bound on
the dimension of its stabilizer is needed.
-/

namespace ZilberPink.Coordinates.PointWitness

open Set CMSweep AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {S : ModelObj} {r : ℕ}

def Covers (V : Variation S.M r) (Y : Subvariety S.X) (T : Set S.X) : Prop :=
  ∃ (F : Finset (ℕ × ℕ)) (H : ℝ), ∀ x ∈ T, HasExtraIn V Y F H x

theorem covers_of_separators {V : Variation S.M r} {Y : Subvariety S.X} {T : Set S.X} {H : ℝ}
    (ht : T ⊆ (Y : Set S.X)) (h : ∀ x ∈ T, PointSeparator.HasSeparator V Y H x) : Covers V Y T :=
  ⟨V.detectorFormats,H,fun x hx => extra_of_separator V Y (ht hx) (h x hx)⟩

theorem not_dense_of_covers {V : Variation S.M r} {Y : Subvariety S.X} {T : Set S.X}
    (ht : T ⊆ (Y : Set S.X)) (h : Covers V Y T) : ¬(Y : Set S.X) ⊆ closure T := by
  obtain ⟨F,H,h⟩ := h
  obtain ⟨D,hD,hn,he⟩ := nonDenseIn V Y F H
  exact fun hu => hn (hu.trans (closure_minimal (fun x hx => he x (ht hx) (h x hx)) hD))

def arithmeticPoints (V : Variation S.M r) (Y : Subvariety S.X) : Set S.X :=
  {x ∈ (Y : Set S.X) | Chow.DefinedOverAlgebraics S.M.chow {x} ∧ V.pointOrbitRank x < V.data.e Y}

def ArithmeticWitnesses : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (W : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X),
    Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _) → Covers W.V Y (arithmeticPoints W.V Y)

def LossWitnesses (hs : S.M.StableOverAlgebraics) (V : Variation S.M r) : Prop :=
  ∀ Y, V.data.p Y = sdim Y → Covers V Y (lostRank hs V Y)

theorem arithmeticWitnesses_iff : ArithmeticWitnesses ↔ ArithmeticPointBound := by
  constructor
  · intro h d q hq W Y ha
    have hn := not_dense_of_covers (fun _ hx => hx.1) (h d q hq W Y ha)
    exact ⟨_,isClosed_closure,hn,fun x hx ha ht => subset_closure ⟨hx,ha,ht⟩⟩
  intro h d q hq W Y ha
  obtain ⟨H,hH⟩ := PointSeparator.arithmeticHeights_iff.mpr h d q hq W Y ha
  exact covers_of_separators (fun _ hx => hx.1) (fun x hx => hH x hx.1 hx.2.1 hx.2.2)

theorem rationalPointTest_iff : RationalPointTest ↔ ArithmeticWitnesses ∧ MovingComparison LossWitnesses := by
  constructor
  · intro h
    refine ⟨arithmeticWitnesses_iff.mpr (arithmetic_of_points h),?_⟩
    intro d q hq B W z hf hr hn h₁ h₂ h₃ h₄ Y hy
    obtain ⟨H,hH⟩ := (PointSeparator.rationalPointTest_iff.mp h).2 d q hq W z hf hr hn h₁ h₂ h₃ h₄ Y hy
    exact covers_of_separators (fun _ hx => hx.1.1) hH
  rintro ⟨ha,h⟩
  refine rationalPointTest_iff_loss.mpr ⟨arithmeticWitnesses_iff.mp ha,?_⟩
  intro d q hq B W z hf hr hn h₁ h₂ h₃ h₄ Y hy
  exact not_dense_of_covers (fun _ hx => hx.1.1) (h d q hq W z hf hr hn h₁ h₂ h₃ h₄ Y hy)

end
end ZilberPink.Coordinates.PointWitness
