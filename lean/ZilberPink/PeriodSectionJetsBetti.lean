import ZilberPink.PeriodSectionJetsNecessity
import ZilberPink.PeriodSectionJetsDegree

/-!
# Reading the section jets in flat coordinates

The derivative is taken in the local flat patch of the
node. A constant matrix can then be applied to both
parts of the jet.
-/

/-!
## The section-jet test for a moving Lie system

Every bounded adaptation of a splitting of the normalized
extension gives the same arithmetic criterion.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag PlaneVariation AffineLine
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

structure System where
  splitting : (D.moving.variation.planeAtlas (line_curve P)).Splitting
  Q : PolMat D.s
  degree : DegreeLE Q (flagBound D.s P.card)
  basis : ∀ t, (evaluate Q t).det ≠ 0
  adapted : (Global.reframe splitting.frame Q basis).Adapted

theorem exists_system : Nonempty (System D) := by
  obtain ⟨E⟩ := (D.moving.variation.planeAtlas (line_curve P)).exists_splitting
  obtain ⟨B,hb,hn,ha⟩ := bounded_adaptation E
  exact ⟨⟨E,B,hb,hn,ha⟩⟩

variable {D} (E : System D)

def System.data : Data D.s :=
  (Global.reframe E.splitting.frame E.Q E.basis).operationData (D.E.adjointMap ℂ)

theorem System.presents : Presents D D.moving.variation.label E.data := presents_operationData D _ E.adapted

def System.frame : Frame P (Global.connection E.splitting.frame) E.data (flagBound D.s P.card) := by
  have h := E.degree.inverse E.basis
  let R := h.choose
  have hr (z) : evaluate R z = (evaluate E.Q z)⁻¹ := h.choose_spec.2 z
  have k := Global.horizontal_reframe E.splitting.frame E.Q E.basis
  refine ⟨E.Q,R,E.degree,h.choose_spec.1,k,?_,?_,?_⟩
  · rw [show evaluate R = fun z => (evaluate E.Q z)⁻¹ from funext hr]
    exact k.inverse fun z _ => E.basis z
  · intro z
    rw [hr,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (E.basis z))]
  intro z
  rw [hr,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.basis z))]

theorem System.numerators : ∃ N, Numerator P E.data N ∧ BoundedBy N (operationBound D.s P.card) := by
  have hk (k : Option (Fin D.s)) : ∃ N : PolMat D.s, DegreeLE N (operationBound D.s P.card) ∧
      ∀ t ∉ P, evaluate N t = poles P t • E.data k t := by
    cases k with
    | none =>
      obtain ⟨N,hN,he⟩ := Global.bounded_connection E.Q E.basis E.splitting E.degree
      refine ⟨N,hN.mono ?_,he⟩
      unfold operationBound
      gcongr <;> omega
    | some i => exact Global.bounded_transformed E.Q E.basis (D.E.adjointMap ℂ) E.splitting E.degree D.flat_bracket i
  choose N hN he using hk
  exact ⟨N,he,hN⟩

theorem System.width (i j : Fin D.s) :
    E.splitting.degree i - E.splitting.degree j ≤ (2*D.s*(3*P.card+2):ℕ) := by
  have hi := (abs_le.mp (degree_bound E.splitting i)).2
  have hj := (abs_le.mp (degree_bound E.splitting j)).1
  push_cast
  linarith only [hi,hj]

def System.Algebraic (S : Finset ℂ) := E.frame.Algebraic S D.moving.variation.label E.splitting.degree

theorem System.arithmetic_iff {S : Finset ℂ} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hs : ∀ t ∈ S, IsAlgebraic ℚ t) (ho : ∀ t ∈ S, t ∉ P)
    (hn : P.card + operationBound D.s P.card + 2*gaugeBound D.s P.card < S.card) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ E.Algebraic S := by
  rw [E.presents.exists_iff_model]
  obtain ⟨N,hN,hd⟩ := E.numerators
  exact ⟨E.frame.algebraic_of_arithmetic hp hs ho (LogDegree.normalSplit_of_splitting E.splitting),
    E.frame.arithmetic_of_algebraic hp hs ho E.width hN hd E.presents.1 hn⟩

def sample (P : Finset ℂ) (r : ℕ) := nodes P (operationBound r P.card) (gaugeBound r P.card)

theorem sample_algebraic (P : Finset ℂ) (r : ℕ) : ∀ t ∈ sample P r, IsAlgebraic ℚ t := by
  intro t ht
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
  exact algebraic_of_finite_orbit ((Set.finite_singleton (n:ℂ)).subset
    (by rintro _ ⟨σ,rfl⟩; exact Set.mem_singleton_iff.mpr (map_natCast σ n)))

theorem System.arithmetic_iff_sample (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ E.Algebraic (sample P D.s) :=
  E.arithmetic_iff hp (sample_algebraic P D.s) (nodes_off P _ _) (nodes_card P _ _)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-!
## Global sections with prescribed orders at infinity

In the normalized logarithmic extension, the polynomial
degree test on each column describes exactly its order
requirement in the last chart of the bundle atlas.
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas

open Matrix Filter PlaneFlag Fuchsian.FilteredLine.SectionJets LogDegree
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} (A : Atlas r)

def Twisted (a : Fin r → ℤ) (F : ℂ → Mat r) : Prop :=
  (∀ i z, z ∈ A.U i → AnalyticAt ℂ (fun t => (A.B i t)⁻¹ * F t) z) ∧
    ∃ K : ℂ → Mat r, AnalyticAt ℂ K 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (A.B A.last t⁻¹)⁻¹ * F t⁻¹ = K t * scale a t

variable {A} (D : A.Splitting) {F : ℂ → Mat r}

theorem Splitting.polynomial_of_twisted (h : A.Twisted D.degree F) :
    ∃ Q ∈ sections D.degree, F = fun z => D.frame.F z * evaluate Q z := by
  let H := fun z => (D.frame.F z)⁻¹ * F z
  have he (z) : F z = D.frame.F z * H z :=
    (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.frame.basis z))).symm
  have ha (z) : AnalyticAt ℂ H z := by
    obtain ⟨i,hi⟩ := A.covers z
    have hn := (A.localDet_ne_iff _ hi).mpr (D.frame.basis z)
    apply (HodgeMinors.analytic_matrix_mul ((analytic_inv_frame_at hn).comp_of_eq (D.frame.analytic i z hi) rfl)
      (h.1 i z hi)).congr
    filter_upwards [(A.opened i).eventually_mem hi] with t ht
    change ((A.B i t)⁻¹ * D.frame.F t)⁻¹ * ((A.B i t)⁻¹ * F t) = _
    have hu := isUnit_iff_ne_zero.mpr (A.basis i t ht)
    rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hu,mul_assoc,mul_nonsing_inv_cancel_left _ _ hu]
  obtain ⟨L,hL,hh⟩ := h.2
  have hk := HodgeMinors.analytic_matrix_mul ((analytic_inv_frame_at D.invertible).comp D.regular.1) hL
  have hf (i j) : ∃ p : Polynomial ℂ, (fun t => H t i j) = p.eval ∧
      (p ≠ 0 → (p.natDegree:ℤ) ≤ D.degree i - D.degree j) := by
    have hr : Leading (fun t => H t i j) (D.degree j - D.degree i)
        (fun t => ((D.K t)⁻¹ * L t) i j) := by
      filter_upwards [D.scaled,hh,self_mem_nhdsWithin,
        ((analytic_det D.regular.1).continuousAt.eventually_ne D.invertible).filter_mono nhdsWithin_le_nhds]
        with t hd ht hn hu
      have hv : D.K t * diagonal (fun j => t^(D.degree j)) * H t⁻¹ =
          (1 : Mat r) * (L t * diagonal (fun j => t^(D.degree j))) := by
        rw [← hd,mul_assoc,← he,ht,one_mul]
        rfl
      simpa only [mul_one] using scaled_entry hn hu hv i j
    simpa only [neg_sub] using hr.polynomial (fun z => analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (ha z) i) j) (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hk i) j)
  choose Q hQ hq using hf
  refine ⟨Q,mem_sections.mpr hq,funext fun z => ?_⟩
  rw [he,show H z = evaluate Q z from Matrix.ext fun i j => congrFun (hQ i j) z]

theorem Splitting.twisted_of_polynomial {Q : PolMat r} (hq : Q ∈ sections D.degree) :
    A.Twisted D.degree (fun z => D.frame.F z * evaluate Q z) := by
  refine ⟨fun i z hi => ?_,?_⟩
  · simp_rw [← mul_assoc]
    exact HodgeMinors.analytic_matrix_mul (D.frame.analytic i z hi) (analytic_evaluate Q z)
  have he (i j) : PoleDegree ∅ (Q i j).eval (D.degree j - D.degree i) :=
    ⟨Q i j,by simp [Fuchsian.poles],by simpa using mem_sections.mp hq i j⟩
  choose b hb ha using fun i j => (he i j).leading
  let B : ℂ → Mat r := fun t i j => b i j t
  have hB : AnalyticAt ℂ B 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha i)
  refine ⟨fun t => D.K t * B t,HodgeMinors.analytic_matrix_mul D.regular.1 hB,?_⟩
  have hh := eventually_all.mpr fun i => eventually_all.mpr (hb i)
  filter_upwards [D.scaled,hh,self_mem_nhdsWithin] with t ht hk hn
  have hr : scale D.degree t * evaluate Q t⁻¹ = B t * scale D.degree t := by
    ext i j
    simp only [scale,diagonal_mul,mul_diagonal]
    change t^(D.degree i) * (Q i j).eval t⁻¹ = b i j t * t^(D.degree j)
    rw [hk i j,← mul_assoc,← zpow_add₀ (show t ≠ 0 from hn),add_sub_cancel,mul_comm]
  rw [← mul_assoc,ht,mul_assoc]
  change D.K t * (scale D.degree t * evaluate Q t⁻¹) = _
  rw [hr,mul_assoc]

theorem Splitting.twisted_iff :
    A.Twisted D.degree F ↔ ∃ Q ∈ sections D.degree, F = fun z => D.frame.F z * evaluate Q z := by
  refine ⟨D.polynomial_of_twisted,?_⟩
  rintro ⟨Q,hQ,rfl⟩
  exact D.twisted_of_polynomial hQ

end
end ZilberPink.Coordinates.PlaneBundle.Atlas

/-! ## Jets in flat coordinates -/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag PlaneVariation Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P S : Finset ℂ} {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

def betti (S : Finset ℂ) (V : Variation M r) (f : ℂ → X) (T F : ℂ → Mat r) : Index S r → ℂ :=
  fun i => (T i.1.val * (if i.2.1 then deriv (V.localBasis f F i.1.val) i.1.val
    else F i.1.val)) i.2.2.1 i.2.2.2

theorem first_betti (F : Global V hf) (Q : PolMat r) {z : ℂ} (hz : z ∉ P) :
    HasDerivAt (V.localBasis f (fun t => F.F t * evaluate Q t) z)
      (F.F z * first F.connection Q z) z := by
  have h := inverse_derivative (F.equation_self hz) (F.C_det ⟨hz,V.covers _⟩)
  have hi := isUnit_iff_ne_zero.mpr (F.basis z)
  have hd := (h.fun_mul (hasDerivAt_evaluate Q z))
  have he : V.localBasis f (fun t => F.F t * evaluate Q t) z =ᶠ[𝓝 z]
      fun t => (F.C (f z) t)⁻¹ * evaluate Q t := by
    filter_upwards [hf.near hz (V.openPatch _ _ (V.covers (f z)))] with t ht
    simp only [Variation.localBasis,Global.C,Variation.nativeBasis,Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det ht)),
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.basis t)),mul_assoc]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  simp only [F.C_self,nonsing_inv_nonsing_inv _ hi,first,mul_sub,neg_mul,mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hi]
  abel

theorem betti_eq_record (F : Global V hf) (ho : ∀ z ∈ S, z ∉ P)
    (Q : PolMat r) (T : ℂ → Mat r) :
    betti S V f T (fun t => F.F t * evaluate Q t) =
      record S F.connection (fun t => T t * F.F t) Q := by
  funext ⟨z,k,i,j⟩
  have hd : deriv (V.localBasis f (fun t => F.F t * evaluate Q t) z.val) z.val =
      F.F z.val * first F.connection Q z.val := (first_betti F Q (ho _ z.property)).deriv
  change (T z.val * (if k then _ else _)) i j =
    (T z.val * F.F z.val * (if k then first F.connection Q z.val else evaluate Q z.val)) i j
  cases k <;> simp only [Bool.false_eq_true,↓reduceIte,hd,mul_assoc]

def bettiSpace (V : Variation M r) (hf : Curve M P f) (S : Finset ℂ) (a : Fin r → ℤ)
    (T : ℂ → Mat r) : Submodule ℂ (Index S r → ℂ) :=
  Submodule.span ℂ (betti S V f T '' {F | (V.planeAtlas hf).Twisted a F})

theorem bettiSpace_eq (D : (V.planeAtlas hf).Splitting) (ho : ∀ z ∈ S, z ∉ P) (T : ℂ → Mat r) :
    bettiSpace V hf S D.degree T =
      space S D.degree (Global.connection D.frame) (fun t => T t * D.frame.F t) := by
  have he : betti S V f T '' {F | (V.planeAtlas hf).Twisted D.degree F} =
      (space S D.degree (Global.connection D.frame) (fun t => T t * D.frame.F t) : Set _) := by
    ext v
    constructor
    · rintro ⟨F,hF,rfl⟩
      obtain ⟨Q,hQ,rfl⟩ := D.polynomial_of_twisted hF
      exact ⟨Q,hQ,(betti_eq_record D.frame ho Q T).symm⟩
    rintro ⟨Q,hQ,rfl⟩
    exact ⟨_,D.twisted_of_polynomial hQ,betti_eq_record D.frame ho Q T⟩
  rw [bettiSpace,he,Submodule.span_eq]

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
