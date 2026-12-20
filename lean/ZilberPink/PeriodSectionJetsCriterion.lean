import ZilberPink.PeriodSectionJetsBetti
import ZilberPink.PeriodSectionJetsFiber

/-!
# A finite Betti-data criterion for filtered Lie descent

Independent linear coordinates may be chosen at the
nodes. They must make the flag standard, the bracket
algebraic and the joint space of germs through order
one of the twisted global sections algebraic.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag PlaneVariation AffineLine
noncomputable section

variable {P S : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

def movingFiber (t : ℂ) : Fiber D.s :=
  Fiber.split D.moving.variation.label (D.moving.variation.H (line P t) (line P t)) (D.E.adjointMap ℂ)

def BettiArithmetic (S : Finset ℂ) (a : Fin D.s → ℤ) : Prop :=
  ∃ (C : Data D.s) (T : ℂ → Mat D.s), AlgebraicBracket S C ∧
    (∀ t ∈ S, Identifies (movingFiber D t) (Fiber.adapted D.moving.variation.label C t) (T t)) ∧
    AlgebraicSpace (bettiSpace D.moving.variation (line_curve P) S a T)

variable {D} (E : System D)

def System.adaptedFrame : Global D.moving.variation (line_curve P) :=
  Global.reframe E.splitting.frame E.Q E.basis

theorem System.identifies {t : ℂ} (ht : t ∉ P) :
    Identifies (movingFiber D t) (Fiber.adapted D.moving.variation.label E.data t) (E.adaptedFrame.F t)⁻¹ :=
  identifies_adapted E.adaptedFrame (D.E.adjointMap ℂ) E.adapted ht

theorem System.mark_eq (T : ℂ → Mat D.s) :
    E.frame.mark T = fun t => T t * (E.adaptedFrame.F t)⁻¹ * E.splitting.frame.F t := by
  funext t
  have he : evaluate E.frame.R t = (evaluate E.Q t)⁻¹ := (inv_eq_right_inv (E.frame.right t)).symm
  change T t * evaluate E.frame.R t = T t * (E.splitting.frame.F t * evaluate E.Q t)⁻¹ * E.splitting.frame.F t
  rw [he,Matrix.mul_inv_rev,mul_assoc,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (E.splitting.frame.basis t)),
    mul_one]

theorem System.betti_iff (ho : ∀ t ∈ S, t ∉ P) : E.Algebraic S ↔ BettiArithmetic D S E.splitting.degree := by
  constructor
  · rintro ⟨C,T,W,h,hc,he⟩
    refine ⟨C,fun t => T t * (E.adaptedFrame.F t)⁻¹,hc,fun t ht => ?_,?_⟩
    · exact (identifies_of_agreement (h t ht)).comp (E.identifies (ho t ht))
    rw [bettiSpace_eq E.splitting ho,← E.mark_eq]
    exact he
  rintro ⟨C,T,hc,h,he⟩
  let U := fun t => T t * E.adaptedFrame.F t
  refine ⟨C,U,fun t => (U t)⁻¹,?_,hc,?_⟩
  · intro t ht
    have hh := (h t ht).comp (E.identifies (ho t ht)).inverse
    rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.adaptedFrame.basis t))] at hh
    exact hh.agreement
  rw [bettiSpace_eq E.splitting ho] at he
  rw [E.mark_eq]
  have hi : (fun t => U t * (E.adaptedFrame.F t)⁻¹ * E.splitting.frame.F t) =
      (fun t => T t * E.splitting.frame.F t) := by
    funext t
    rw [show U t = T t * E.adaptedFrame.F t from rfl,mul_assoc (T t),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.adaptedFrame.basis t)),mul_one]
  rwa [hi]

theorem arithmetic_iff_betti (D : V.MonodromySplit (smooth P) z)
    (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hs : ∀ t ∈ S, IsAlgebraic ℚ t) (ho : ∀ t ∈ S, t ∉ P)
    (hn : P.card + operationBound D.s P.card + 2*gaugeBound D.s P.card < S.card) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ BettiArithmetic D S F.degree := by
  obtain ⟨B,hb,hB,ha⟩ := bounded_adaptation F
  let E : System D := ⟨F,B,hb,hB,ha⟩
  exact (E.arithmetic_iff hp hs ho hn).trans (E.betti_iff ho)

theorem arithmetic_iff_betti_sample (D : V.MonodromySplit (smooth P) z)
    (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔
      BettiArithmetic D (sample P D.s) F.degree :=
  arithmetic_iff_betti D F hp (sample_algebraic P D.s) (nodes_off P _ _) (nodes_card P _ _)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
