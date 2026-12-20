import ZilberPink.ModularDescentCharts
import ZilberPink.ArithmeticRetractMoving
import ZilberPink.EllipticModularSystems
import ZilberPink.PeriodOrderRepresentation
import ZilberPink.RemarkingData

/-!
# Descent for integral elliptic systems in arbitrary markings
-/

namespace ZilberPink.Legendre.ModularDescent

open Filter Set Coordinates Fuchsian AffineLine
noncomputable section

variable {P : Finset ℂ} {U : UpperCharts (model P)}

theorem nonconstant (h : 0 < U.variation.data.p (whole (Space P))) : ¬ ∃ c, ∀ x, U.jValue x = c := by
  rintro ⟨c,hc⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  let V := U.variation
  let hΓ := U.monodromy_le_level z
  apply h.ne'
  apply V.period_eq_zero_of_chosenPeriodMap_constant hΓ
  intro x _ y _
  rw [← V.hodgePeriodMap_eq_iff (smooth P) hΓ x y]
  apply Subtype.ext
  apply Modular.injective_polarizedJ
  rw [U.period_jValue (smooth P) z x,U.period_jValue (smooth P) z y,hc,hc]

variable {r : ℕ} {V W : Variation (model P) r} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)

include hp in
theorem arithmetic_of_flat (h : ArithmeticConnection W) (T : Space P → RationalChange r)
    (ht : ∀ x, (model P).Near x (fun y => ∃ (hy : y ∈ V.patch x) (hk : y ∈ W.patch x),
      T y * V.transition (V.covers y) hy = W.transition (W.covers y) hk * T x)) :
    ArithmeticConnection V := by
  apply h.retract hp (T:=fun y => (T y).l) (S:=fun y => ((T y)⁻¹).l)
  · intro x
    refine (ht x).mono ?_
    rintro y ⟨hy,hk,he⟩
    exact ⟨hy,hk,by rw [← RationalChange.mul_l,← RationalChange.mul_l,he]⟩
  · intro x
    refine (ht x).mono ?_
    rintro y ⟨hy,hk,he⟩
    refine ⟨hk,hy,?_⟩
    have ht' : (T y)⁻¹ * W.transition (W.covers y) hk = V.transition (V.covers y) hy * (T x)⁻¹ :=
      eq_mul_inv_iff_mul_eq.mpr (by rw [mul_assoc,← he,inv_mul_cancel_left])
    rw [← RationalChange.mul_l,← RationalChange.mul_l,ht']
  intro z
  rw [← RationalChange.mul_l,inv_mul_cancel]
  rfl

include hp in
theorem arithmetic_of_same (h : ArithmeticConnection W) (hc : V.change = W.change) : ArithmeticConnection V := by
  apply arithmetic_of_flat hp h (fun _ => 1)
  intro x
  refine ((V.openPatch _ _ (V.covers x)).and (W.openPatch _ _ (W.covers x))).mono ?_
  rintro y ⟨hy,hk⟩
  refine ⟨hy,hk,?_⟩
  rw [one_mul,mul_one]
  apply RationalChange.eq_of_left_eq
  change (V.change y x y).map (Int.castRingHom ℂ) = (W.change y x y).map (Int.castRingHom ℂ)
  rw [hc]

include hp in
theorem arithmetic_of_remarking {z : Space P} (D : V.ReferenceLattice z)
    (h : ArithmeticConnection (D.variation (smooth P))) : ArithmeticConnection V := by
  apply arithmetic_of_flat hp h D.marking
  intro x
  let W := D.variation (smooth P)
  refine (W.openPatch _ _ (W.covers x)).mono fun y hy => ⟨V.connectedPatch_subset x hy,hy,?_⟩
  rw [D.transition_eq,mul_assoc,inv_mul_cancel,mul_one]

include hp in
theorem arithmetic_elliptic {V : Variation (model P) 2} (he : V.IsElliptic)
    (hn : 0 < V.data.p (whole (Space P))) : ArithmeticConnection V := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨s,hs⟩ := he.2
  obtain ⟨D,_,hD⟩ := UpperCharts.exists_positive_lattice V he.1 z
  let W := D.variation (smooth P)
  have hq (i) : W.Q i = D.e.pushPairing D.Q := rfl
  let U := UpperCharts.fromOriented W he.1 s hs hq hD
  have hl : U.variation.LocalHodgeQuotient W := by
    refine ⟨he.1.symm,fun x => ⟨x,x,MTQuotient.identity 2,?_⟩⟩
    refine (W.openPatch _ _ (W.covers x)).mono fun y hy => ⟨hy,hy,fun t _ => ?_⟩
    change 1 * torusOperator 1 U.variation.label (U.variation.H x y) t =
      torusOperator 1 W.label (W.H x y) t * 1
    rw [one_mul,mul_one]
    exact torusOperator_eq_of_pieces_eq _ _ _ _ _ (U.variation.polarized x y hy).basis
      (W.polarized x y hy).basis (fun p => (UpperCharts.fromOriented_pieces W he.1 s hs hq hD hy p).symm) t
  have hv := hl.representation.period_le (smooth P) (whole (Space P))
  rw [show W.data = V.data from D.data_eq _] at hv
  exact arithmetic_of_remarking hp D (arithmetic_of_same hp (arithmetic_upper hp (nonconstant (hn.trans_le hv))) rfl)

end
end ZilberPink.Legendre.ModularDescent
