import ZilberPink.GaugeCorrectionVector
import ZilberPink.PeriodSectionJetsCriterion

/-!
# Testing arithmeticity with vector spaces of sections alone

Neither the unknown coordinate changes at the nodes
nor the section-space test involve a Lie bracket.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag PlaneVariation AffineLine
noncomputable section

variable {P S : Finset ℂ} {r b : ℕ} {A : ℂ → Mat r} {U : Data r} (D : Frame P A U b)

def Frame.forget : Frame P A (vectorData U) b :=
  ⟨D.Q,D.R,D.hQ,D.hR,D.forward,D.backward,D.left,D.right⟩

theorem vector_numerator {N : Numerators r} {d : ℕ} (h : Numerator P U N) (hd : BoundedBy N d) :
    ∃ M, Numerator P (vectorData U) M ∧ BoundedBy M d := by
  refine ⟨fun k => k.elim (N none) (fun _ => 0),?_,?_⟩
  · rintro (_|i) z hz
    · exact h none z hz
    change evaluate 0 z = _ • (0 : Mat r)
    rw [smul_zero]
    exact map_zero (Polynomial.evalRingHom z).mapMatrix
  rintro (_|i)
  · exact hd none
  intro j k
  exact Nat.zero_le _

def BettiVector (W : Variation (model P) r) (S : Finset ℂ) (a : Fin r → ℤ) : Prop :=
  ∃ T : ℂ → Mat r, (∀ t ∈ S, (T t).det ≠ 0 ∧ ∀ p v, (T t).mulVec v ∈ step W.label 1 p ↔
      v ∈ step W.label (W.H (line P t) (line P t)) p) ∧
    AlgebraicSpace (bettiSpace W (line_curve P) S a T)

variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}

theorem BettiArithmetic.vector {a : Fin D.s → ℤ} (h : BettiArithmetic D S a) :
    BettiVector D.moving.variation S a := by
  obtain ⟨_,T,_,ht,he⟩ := h
  exact ⟨T,fun z hz => ⟨(ht z hz).det,(ht z hz).flag⟩,he⟩

theorem System.forget_algebraic (E : System D) (ho : ∀ t ∈ S, t ∉ P)
    (h : BettiVector D.moving.variation S E.splitting.degree) :
    E.frame.forget.Algebraic S D.moving.variation.label E.splitting.degree := by
  obtain ⟨T,hT,he⟩ := h
  let U := vectorData E.data
  let K := fun t => T t * E.adaptedFrame.F t
  refine ⟨U,K,fun t => (K t)⁻¹,?_,?_,?_⟩
  · intro t ht
    apply Identifies.agreement
    have hi := (E.identifies (ho t ht)).inverse
    rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.adaptedFrame.basis t))] at hi
    refine ⟨?_,fun p v => ?_,fun u v => ?_⟩
    · unfold K
      rw [det_mul]
      exact mul_ne_zero (hT t ht).1 hi.det
    · change (T t * E.adaptedFrame.F t).mulVec v ∈ step _ 1 p ↔ v ∈ step _ 1 p
      rw [← mulVec_mulVec,(hT t ht).2]
      exact hi.flag p v
    change (K t).mulVec (bracket (vectorData E.data) t u v) = bracket (vectorData E.data) t _ _
    rw [vectorData_bracket,vectorData_bracket,mulVec_zero]
  · exact fun _ _ _ _ _ => isAlgebraic_zero
  rw [bettiSpace_eq E.splitting ho] at he
  change AlgebraicSpace (space S _ _ (E.frame.mark K))
  rw [E.mark_eq]
  have hi : (fun t => K t * (E.adaptedFrame.F t)⁻¹ * E.splitting.frame.F t) =
      (fun t => T t * E.splitting.frame.F t) := by
    funext t
    rw [show K t = T t * E.adaptedFrame.F t from rfl,mul_assoc (T t),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.adaptedFrame.basis t)),mul_one]
  rwa [hi]

theorem arithmetic_iff_vector (D : V.MonodromySplit (smooth P) z)
    (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hs : ∀ t ∈ S, IsAlgebraic ℚ t) (ho : ∀ t ∈ S, t ∉ P)
    (hn : P.card + operationBound D.s P.card + 2*gaugeBound D.s P.card < S.card) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ BettiVector D.moving.variation S F.degree := by
  constructor
  · exact fun h => ((arithmetic_iff_betti D F hp hs ho hn).mp h).vector
  intro h
  obtain ⟨B,hb,hB,ha⟩ := bounded_adaptation F
  let E : System D := ⟨F,B,hb,hB,ha⟩
  obtain ⟨N,hN,hN'⟩ := E.numerators
  obtain ⟨M,hM,hM'⟩ := vector_numerator hN hN'
  apply (E.presents.arithmetic_iff_vectorData hp).mpr
  exact E.frame.forget.arithmetic_of_algebraic hp hs ho E.width hM hM' E.presents.1.vectorData hn
    (E.forget_algebraic ho h)

theorem arithmetic_iff_vector_sample (D : V.MonodromySplit (smooth P) z)
    (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔
      BettiVector D.moving.variation (sample P D.s) F.degree :=
  arithmetic_iff_vector D F hp (sample_algebraic P D.s) (nodes_off P _ _) (nodes_card P _ _)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
