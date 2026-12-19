import ZilberPink.HCAdjoint
import ZilberPink.HCComposition

/-!
# Local Hodge subobjects of a polarized variation

An inclusion in flat markings gives a quotient in the opposite
direction. The two polarizations are fixed in their respective
markings, so the same adjoint works throughout the neighborhood.
The inclusions need not glue globally.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r s t : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (W : Variation M s)

def ChartInclusion (i j : X) (A : Matrix (Fin r) (Fin s) ℂ) (y : X) : Prop :=
  y ∈ V.patch i ∧ y ∈ W.patch j ∧ ∀ z : ℂ, z ≠ 0 →
    A * torusOperator W.weight W.label (W.H j y) z =
      torusOperator V.weight V.label (V.H i y) z * A

/-- At each point there is one fixed rational Hodge embedding of
`W` into `V` on a neighborhood, in a pair of flat markings. -/
def LocalHodgeSubobject : Prop :=
  V.weight = W.weight ∧ ∀ x, ∃ (i j : X) (A : Matrix (Fin r) (Fin s) ℂ),
    (∀ σ : ℂ ≃+* ℂ, A.map σ = A) ∧ Function.Injective A.mulVec ∧
      M.Near x (V.ChartInclusion W i j A)

variable {V W} {i j x : X} {A : Matrix (Fin r) (Fin s) ℂ}

theorem exists_chartQuotient_of_inclusion (hw : V.weight = W.weight)
    (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hi : Function.Injective A.mulVec)
    (h : M.Near x (V.ChartInclusion W i j A)) :
    ∃ P : MTQuotient r s, (W.Q j).map (algebraMap ℚ ℂ) * P.q =
        A.transpose * (V.Q i).map (algebraMap ℚ ℂ) ∧ M.Near x (V.ChartQuotient W i j P) := by
  have hb := V.polarized i x h.self.1
  have hc := W.polarized j x h.self.2.1
  have he := h.self.2.2 Complex.I Complex.I_ne_zero
  rw [← hw] at hc he
  obtain ⟨P, hp, _⟩ := MTQuotient.exists_adjoint hb hc hr hi he
  refine ⟨P, hp, h.mono fun y hy => ⟨hy.1, hy.2.1, ?_⟩⟩
  have hc' := W.polarized j y hy.2.1
  have he' := hy.2.2
  rw [← hw] at hc' he'
  exact MTQuotient.compatible_of_adjoint (V.polarized i y hy.1) hc' he' hp

theorem LocalHodgeSubobject.quotient (h : V.LocalHodgeSubobject W) : V.LocalHodgeQuotient W := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨i, j, A, hr, hi, ha⟩ := h.2 x
  obtain ⟨P, _, hp⟩ := exists_chartQuotient_of_inclusion h.1 hr hi ha
  exact ⟨i, j, P, hp⟩

theorem LocalHodgeQuotient.of_subquotient {U : Variation M t}
    (h : V.LocalHodgeSubobject U) (k : U.LocalHodgeQuotient W) : V.LocalHodgeQuotient W :=
  h.quotient.trans k

end ZilberPink.Coordinates.Variation
