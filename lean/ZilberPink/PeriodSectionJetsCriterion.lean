import ZilberPink.PeriodSectionJetsBetti
import ZilberPink.PeriodSectionJetsMarking

/-!
# A finite Betti-data criterion for filtered Lie descent

Independent linear coordinates may be chosen at the
nodes. They must make the flag standard, the bracket
algebraic and the joint space of germs through order
one of the twisted global sections algebraic.
-/

/-!
## Filtration and bracket under a change of node coordinates
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneVariation
noncomputable section

variable {r : ℕ}

structure Fiber (r : ℕ) where
  filtration : ℤ → Set (Vec r)
  op : Vec r → Vec r → Vec r

def Fiber.adapted (a : Fin r → ℤ) (U : Data r) (z : ℂ) : Fiber r :=
  ⟨step a 1,bracket U z⟩

def Fiber.split (a : Fin r → ℤ) (H : Mat r) (J : Operation r) : Fiber r :=
  ⟨step a H,fun u v => (J u).mulVec v⟩

structure Identifies (A B : Fiber r) (M : Mat r) : Prop where
  det : M.det ≠ 0
  flag : ∀ p v, M.mulVec v ∈ B.filtration p ↔ v ∈ A.filtration p
  bracket : ∀ u v, M.mulVec (A.op u v) = B.op (M.mulVec u) (M.mulVec v)

variable {A B C : Fiber r} {M N : Mat r} {a : Fin r → ℤ} {U V : Data r} {z : ℂ}

theorem Identifies.comp (h : Identifies B C N) (k : Identifies A B M) : Identifies A C (N*M) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero h.det k.det,fun p v => ?_,fun u v => ?_⟩
  · rw [← mulVec_mulVec,h.flag,k.flag]
  simp only [← mulVec_mulVec,k.bracket,h.bracket]

theorem Identifies.inverse (h : Identifies A B M) : Identifies B A M⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr h.det
  refine ⟨(M.isUnit_nonsing_inv_det hu).ne_zero,fun p v => ?_,fun u v => ?_⟩
  · rw [← h.flag,mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have he := h.bracket (M⁻¹.mulVec u) (M⁻¹.mulVec v)
  simp only [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec] at he
  rw [← he,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]

theorem identifies_of_agreement (h : Agreement a U V z M N) :
    Identifies (Fiber.adapted a U z) (Fiber.adapted a V z) M := by
  refine ⟨det_ne_zero_of_right_inverse h.right,fun p v => ⟨fun hv => ?_,fun hv => (upper_iff M).mp h.forward.1 p hv⟩,h.forward.2⟩
  have ht := (upper_iff N).mp h.backward.1 p hv
  rwa [mulVec_mulVec,h.left,one_mulVec] at ht

theorem Identifies.respects (h : Identifies (Fiber.adapted a U z) (Fiber.adapted a V z) M) :
    Respects a U V z M := ⟨(upper_iff M).mpr fun p v => (h.flag p v).mpr,h.bracket⟩

theorem Identifies.agreement (h : Identifies (Fiber.adapted a U z) (Fiber.adapted a V z) M) :
    Agreement a U V z M M⁻¹ :=
  ⟨nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
    h.respects,h.inverse.respects⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {L : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {W : Variation L r} {hf : Curve L P f}

theorem identifies_adapted (F : Global W hf) (J : Operation r) (h : F.Adapted) (hz : z ∉ P) :
    Identifies (Fiber.split W.label (W.H (f z) (f z)) J)
      (Fiber.adapted W.label (F.operationData J) z) (F.F z)⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr (F.basis z)
  refine ⟨((F.F z).isUnit_nonsing_inv_det hu).ne_zero,fun p v => ?_,fun u v => ?_⟩
  · change _ ∈ step W.label 1 p ↔ _ ∈ step W.label (W.H (f z) (f z)) p
    have he : step W.label (F.H z) p = (F.F z)⁻¹.mulVec '' step W.label (W.H (f z) (f z)) p :=
      columnSpace_mul ..
    rw [← h z hz p,he]
    refine ⟨?_,fun hv => ⟨v,hv,rfl⟩⟩
    rintro ⟨w,hw,hv⟩
    have hh := congrArg (F.F z).mulVec hv
    simp only [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec] at hh
    rwa [hh] at hw
  have he := J.transformed_sum (F.F z)⁻¹ ((F.F z)⁻¹.mulVec u) ((F.F z)⁻¹.mulVec v)
  have hr (w) : ((F.F z)⁻¹)⁻¹.mulVec ((F.F z)⁻¹.mulVec w) = w := by
    rw [nonsing_inv_nonsing_inv _ hu,mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  rw [hr,hr] at he
  exact he

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-! ## The criterion for filtered descent -/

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
