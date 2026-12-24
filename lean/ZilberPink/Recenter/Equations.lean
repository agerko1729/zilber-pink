import ZilberPink.LineJetGerm
import ZilberPink.InfinitesimalTransport
import ZilberPink.Recenter.Paths
import ZilberPink.LegendreGermPair

/-!
# Comparison of filtered ordinary differential equations
-/

/-!
## Continuing a filtered comparison with moving punctures

Rational equations are conjugated coefficientwise. Horizontal solutions
are compared by their jets at conjugate centers. Existence of a comparison
germ propagates on the complement of the two sets of poles, even when
analytic continuation around a loop can change the comparison.
-/

namespace ZilberPink.Fuchsian.FilteredLine
open Coordinates Filter DiskFlow OrbitDescent.Jet Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {x y : ℂ} {A B : Data r}

def genericAct (A : Data r) (σ : ℂ ≃+* ℂ) : Data r := fun k t => (A k (σ.symm t)).map σ

theorem RationalInParameter.generic_acted (ha : RationalInParameter P A) (σ : ℂ ≃+* ℂ) :
    RationalInParameter (P.image σ) (genericAct A σ) := by
  intro k
  obtain ⟨n, p, h⟩ := ha k
  refine ⟨n, fun i j => (p i j).map σ.toRingHom, fun z hz i j => ?_⟩
  obtain ⟨u, rfl⟩ := σ.surjective z
  have hu : u ∉ P := fun hu => hz (Finset.mem_image_of_mem _ hu)
  have hp : σ (poles P u) = poles (P.image σ) (σ u) := by
    rw [poles, poles, Finset.prod_image σ.injective.injOn, map_prod]
    simp only [map_sub]
  change σ (A k (σ.symm (σ u)) i j) = _
  rw [σ.symm_apply_apply, h u hu, map_div₀, map_pow, hp]
  exact congrArg (· / _) (Polynomial.eval_map_apply (p := p i j) σ.toRingHom u).symm

theorem generic_not_mem_image (σ : ℂ ≃+* ℂ) (hx : x ∉ P) (he : σ x = y) : y ∉ P.image σ := by
  rintro h
  obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp h
  exact hx (σ.injective (hu'.trans he.symm) ▸ hu)

namespace LineJet.Flow
open private direct_entry reverse_entry from ZilberPink.LineJetState
variable (F : Flow A x) (G : Flow B y) (σ : ℂ ≃+* ℂ)

private theorem poly_pair (p : Polynomial ℂ) :
    RationalPair σ F.state G.state (fun t => p.eval (x+t)) (fun t => σ (p.eval (σ.symm (y+t)))) := by
  have hv : RationalPair σ F.state G.state (fun t => x+t) (fun t => y+t) := RationalPair.coord none
  have hp (k : ℕ) : RationalPair σ F.state G.state (fun t => (x+t)^k) (fun t => (y+t)^k) := by
    induction k with
    | zero => simpa only [pow_zero, map_one] using RationalPair.const (σ := σ) (x := F.state) (y := G.state) 1
    | succ k ih => simpa only [pow_succ] using ih.mul hv
  simp_rw [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, σ.apply_symm_apply]
  exact RationalPair.sum _ _ _ fun i _ => (RationalPair.const _).mul (hp i)

theorem generic_coefficient (ha : RationalInParameter P A) (hx : x ∉ P) (he : σ x = y) (k i j) :
    RationalPair σ F.state G.state (fun t => A k (x+t) i j) (fun t => genericAct A σ k (y+t) i j) := by
  obtain ⟨m, q, hq⟩ := ha k
  let p := (polePolynomial P)^m
  have hp (t) : p.eval t = poles P t ^ m := by simp only [p, Polynomial.eval_pow, eval_polePolynomial]
  have hn : p.eval x ≠ 0 := by rw [hp]; exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hx)
  have hi := (poly_pair F G σ p).inv (by simpa only [add_zero] using hn)
    (by simpa only [add_zero, ← he, σ.symm_apply_apply, map_ne_zero] using hn)
  apply ((poly_pair F G σ (q i j)).mul hi).congr
  · filter_upwards [(translate x).eventually (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx)] with t ht
    rw [hq _ ht, hp, div_eq_mul_inv]
  have hu := (translate y).eventually ((P.image σ).finite_toSet.isClosed.isOpen_compl.eventually_mem
    (generic_not_mem_image σ hx he))
  filter_upwards [hu] with t ht
  have hv : σ.symm (y+t) ∉ P := fun hv => ht (Finset.mem_image.mpr ⟨_, hv, σ.apply_symm_apply _⟩)
  change _ = σ (A k (σ.symm (y+t)) i j)
  rw [hq _ hv, hp, map_div₀, div_eq_mul_inv]

theorem generic_ode (G : Flow (genericAct A σ) y) (ha : RationalInParameter P A)
    (hx : x ∉ P) (he : σ x = y) : ConjugateODE σ F.state G.state := by
  refine ⟨F.analytic_state, G.analytic_state, ?_, ?_⟩
  · rintro (_|⟨(_|_), i, j⟩)
    · simpa [state] using he
    all_goals simp only [state, direct_zero, reverse_zero, Matrix.one_apply]; split <;> simp
  rintro (_|⟨(_|_), i, j⟩)
  · have hd (z : ℂ) : deriv (fun t : ℂ => z+t) = fun _ => 1 :=
      funext fun t => ((hasDerivAt_id' t).const_add z).deriv
    simpa only [state, hd, map_one] using RationalPair.const (σ := σ) (x := F.state) (y := G.state) 1
  · apply RationalPair.congr _ (reverse_entry F i j) (reverse_entry G i j)
    exact (RationalPair.sum Finset.univ _ _ fun k _ => RationalPair.mul (RationalPair.coord (some (false, i, k)))
      (F.generic_coefficient G σ ha hx he none k j)).neg
  apply RationalPair.congr _ (direct_entry F i j) (direct_entry G i j)
  exact RationalPair.sum Finset.univ _ _ fun k _ => (F.generic_coefficient G σ ha hx he none i k).mul
    (RationalPair.coord (some (true, k, j)))

variable {F G σ}
private theorem generic_transfer {f g h k : ℂ → ℂ} (H : ConjugateODE σ F.state G.state)
    (a : RationalPair σ F.state G.state f g) (b : RationalPair σ F.state G.state h k)
    (e : f =ᶠ[𝓝 0] h) : g =ᶠ[𝓝 0] k := by
  have c := a.add b.neg
  have h₀ : (fun t => f t + -h t) =ᶠ[𝓝 0] (fun _ => 0) := e.mono fun _ hh => by simp only [hh, add_neg_cancel]
  have ht : analyticOrderAt (fun t => g t + -k t) 0 = ⊤ := by
    by_contra hn
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt hn
    apply hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (c.analytic H).2).mpr ?_)
    intro i _
    rw [← c.iterated H i, h₀.iteratedDeriv_eq i]
    simp
  exact (analyticOrderAt_eq_top.mp ht).mono fun _ hv => sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hv)

theorem Flat.generic_acted (hf : F.Flat) (σ : ℂ ≃+* ℂ) (G : Flow (genericAct A σ) y)
    (ha : RationalInParameter P A) (hx : x ∉ P) (he : σ x = y) : G.Flat := by
  let R := RationalPair σ F.state G.state
  let D := genericAct A σ
  let V (u v : ℂ → Coordinates.Vec r) := ∀ i, R (fun t => u t i) (fun t => v t i)
  have mv {M N : ℂ → Mat r} {u v : ℂ → Coordinates.Vec r}
      (hm : ∀ i j, R (fun t => M t i j) (fun t => N t i j)) (h : V u v) :
      V (fun t => (M t).mulVec (u t)) (fun t => (N t).mulVec (v t)) :=
    fun i => RationalPair.sum Finset.univ _ _ fun j _ => RationalPair.mul (hm i j) (h j)
  have br {b c : ℂ → ℂ} {u v w z : ℂ → Coordinates.Vec r}
      (h : ∀ k i j, R (fun t => A (some k) (b t) i j) (fun t => D (some k) (c t) i j))
      (p : V u v) (q : V w z) :
      V (fun t => bracket A (b t) (u t) (w t)) (fun t => bracket D (c t) (v t) (z t)) := by
    intro i
    simp only [bracket, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact RationalPair.sum Finset.univ _ _ fun k _ => RationalPair.mul (p k) (mv (h k) q i)
  let e := (1 : Mat r).col
  have hv (j) : V (fun _ => e j) (fun _ => e j) := by
    intro i
    have h : σ (e j i) = e j i := by simp only [e, col_apply, one_apply]; split <;> simp
    simpa only [R, h] using RationalPair.const (σ := σ) (x := F.state) (y := G.state) (e j i)
  have hc (k i j) : R (fun _ => A (some k) x i j) (fun _ => D (some k) y i j) := by
    change R _ (fun _ => σ (A (some k) (σ.symm y) i j))
    rw [← he, σ.symm_apply_apply]
    exact RationalPair.const _
  have hd (i j) : R (fun t => F.direct t i j) (fun t => G.direct t i j) := RationalPair.coord (some (true, i, j))
  have ht (j k i) : ∀ᶠ t in 𝓝 0,
      (G.direct t).mulVec (bracket D y (e j) (e k)) i =
        bracket D (y+t) ((G.direct t).mulVec (e j)) ((G.direct t).mulVec (e k)) i := by
    have hl := mv hd (br (b := fun _ => x) (c := fun _ => y) hc (hv j) (hv k)) i
    have hr := br (b := fun t => x+t) (c := fun t => y+t) (fun l => F.generic_coefficient G σ ha hx he (some l))
      (mv hd (hv j)) (mv hd (hv k)) i
    apply generic_transfer (F.generic_ode σ G ha hx he) hl hr
    exact ((translate x).eventually hf).mono fun _ hh => congrFun (hh (e j) (e k)) i
  apply untranslate
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr (ht j k)] with t hh
  exact bracketMap_of_cols (Q := 1) (by simp) fun j k => funext (hh j k)

end LineJet.Flow

end
end ZilberPink.Fuchsian.FilteredLine

/-! ## Continuation and arithmetic specializations -/

namespace ZilberPink.Fuchsian.FilteredLine
open Coordinates Filter DiskFlow Metric OrbitDescent.Jet Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P Q : Finset ℂ} {r : ℕ} {x y : ℂ} {a : Fin r → ℤ} {A B : Data r}

theorem RationalInParameter.acted (ha : RationalInParameter P A) (σ : ArithmeticAut) :
    RationalInParameter (P.image σ) (act A σ) :=
  ha.generic_acted σ.toRingEquiv

theorem germ_exists_of_germ (ha : RationalInParameter P A) (hb : RationalInParameter Q B)
    (hx : x ∉ P ∪ Q) (hy : y ∉ P ∪ Q) (h : ∃ M, Germ a A B x M) :
    ∃ M, Germ a A B y M := by
  letI := PathCover.pathConnected_punctured (P ∪ Q)
  let f := fun t : PathCover.punctured (P ∪ Q) => ∃ M, Germ a A B t.val M
  have hh : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    obtain ⟨ht, hu⟩ := not_or.mp (Finset.mem_union.not.mp t.property)
    obtain ⟨U, _, hl⟩ := exists_fundamental (ha.analytic none ht)
    obtain ⟨W, _, hr⟩ := exists_fundamental (hb.analytic none hu)
    have hp := P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht
    have hq := Q.finite_toSet.isClosed.isOpen_compl.eventually_mem hu
    obtain ⟨R, hR, hk⟩ := Metric.mem_nhds_iff.mp ((hp.and hq).and (hl.and hr))
    let D : ComparisonDisk A B (ball t.val R) := ⟨U, W, isOpen_ball, (convex_ball _ _).isPreconnected,
      fun _ hz i => ha.analytic i (hk hz).1.1, fun _ hz i => hb.analytic i (hk hz).1.2,
      fun _ hz => (hk hz).2.1, fun _ hz => (hk hz).2.2⟩
    have he (u v : PathCover.punctured (P ∪ Q)) (h₁ : u.val ∈ ball t.val R)
        (h₂ : v.val ∈ ball t.val R) : f u → f v := by
      rintro ⟨M, hM⟩
      obtain ⟨S, T, _, hs⟩ := D.extend h₁ hM
      exact ⟨_, along_germ isOpen_ball hs h₂⟩
    have h₀ := mem_ball_self (x := t.val) hR
    filter_upwards [continuous_subtype_val.continuousAt.eventually (isOpen_ball.eventually_mem h₀)] with w hw
    exact propext ⟨he w t hw h₀, he t w h₀ hw⟩
  exact (hh.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩).mp h

theorem not_mem_image (σ : ArithmeticAut) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) : x ∉ P.image σ :=
  generic_not_mem_image σ.toRingEquiv hx (σ.fix hq)

namespace LineJet.Flow
variable (F : Flow A x) (G : Flow B x)

theorem moving_coefficient (ha : RationalInParameter P A) (hz : IsAlgebraic ℚ x)
    (hx : x ∉ P) (σ : ArithmeticAut) (k i j) :
    F.Pair G σ (fun t => A k (x+t) i j) (fun t => act A σ k (x+t) i j) :=
  F.generic_coefficient G σ.toRingEquiv ha hx (σ.fix hz) k i j

variable (σ : ArithmeticAut)

theorem moving_ode (G : Flow (act A σ) x) (ha : RationalInParameter P A)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) : ConjugateODE σ.toRingEquiv F.state G.state :=
  F.generic_ode σ.toRingEquiv G ha hx (σ.fix hq)

variable {F G σ}

theorem Flat.moving_acted (hf : F.Flat) (σ : ArithmeticAut) (G : Flow (act A σ) x)
    (ha : RationalInParameter P A) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    G.Flat :=
  hf.generic_acted σ.toRingEquiv G ha hx (σ.fix hq)

end LineJet.Flow
end
end ZilberPink.Fuchsian.FilteredLine

/-!
## Flag coordinates of a normalized horizontal solution

Multiplying by a horizontal frame turns the moving filtration into
the coordinate filtration. Invertible upper block matrices preserve
that filtration. The unique normalized lowering frame is a rational
expression in the solution matrix near the center.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian FilteredLine LineJet Matrix Filter OrbitDescent.Jet
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {C D E : Mat r} {σ : ArithmeticAut}

theorem mul_det (h : C.det ≠ 0) (k : D.det ≠ 0) : (C * D).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero h k

theorem inv_det (h : C.det ≠ 0) : C⁻¹.det ≠ 0 :=
  (C.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h)).ne_zero

namespace Generic
variable {σ : ℂ ≃+* ℂ}

theorem map_det (h : C.det ≠ 0) : (C.map σ).det ≠ 0 := by
  change (σ.toRingHom.mapMatrix C).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero σ).mpr h

theorem upper_map (h : upper a C) : upper a (C.map σ) :=
  fun i j hij => by change σ (C i j) = 0; rw [h i j hij, map_zero]

end Generic

theorem map_det (h : C.det ≠ 0) : (C.map σ).det ≠ 0 := Generic.map_det (σ := σ.toRingEquiv) h

theorem upper_map (h : upper a C) : upper a (C.map σ) := Generic.upper_map (σ := σ.toRingEquiv) h

theorem step_mul (a : Fin r → ℤ) (C D : Mat r) (p : ℤ) :
    step a (C * D) p = C.mulVec '' step a D p := columnSpace_mul ..

theorem step_eq_iff (h : C.det ≠ 0) : (∀ p, step a C p = step a 1 p) ↔ upper a C := by
  have he (p) : step a C p = C.mulVec '' step a 1 p := by rw [← step_mul, mul_one]
  constructor
  · intro k
    exact (upper_iff _).mpr fun p v hv => (k p) ▸ (he p).symm ▸ Set.mem_image_of_mem _ hv
  intro k p
  rw [he]
  refine Set.Subset.antisymm ((upper_iff _).mp k p).image_subset fun v hv => ?_
  refine ⟨C⁻¹.mulVec v, (upper_iff _).mp (upper_inverse h k) p hv, ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem step_cancel (h : C.det ≠ 0) {p : ℤ}
    (k : step a (C * D) p = step a (C * E) p) : step a D p = step a E p := by
  have he := congrArg (fun S => C⁻¹.mulVec '' S) k
  simpa only [← step_mul, ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mul] using he

/-- In the frame with equation matrix L the flag is standard. -/
def Encodes (a : Fin r → ℤ) (L U : Mat r) :=
  U.det ≠ 0 ∧ (∀ i j, a j ≤ a i → U i j = (1 : Mat r) i j) ∧ upper a (L * U)

theorem Encodes.unique (h : Encodes a C D) (k : Encodes a C E) (hc : C.det ≠ 0) : D = E := by
  refine LowerGauge.eq_of_lower_step_eq hc h.1 k.1 h.2.1 k.2.1 fun p => ?_
  rw [(step_eq_iff (mul_det hc h.1)).mpr h.2.2 p, (step_eq_iff (mul_det hc k.1)).mpr k.2.2 p]

variable {A B : FilteredLine.Data r} {x : ℂ}

def coordinates (a : Fin r → ℤ) (F : Flow A x) (C : Mat r) (t : ℂ) :=
  LowerGauge.sliceCoordinates a 1 ((F.direct t * C)⁻¹ * C)

theorem encodes_coordinates (F : Flow A x) (hc : C.det ≠ 0) (h : upper a C) :
    ∀ᶠ t in 𝓝 0, Encodes a (F.direct t * C) (coordinates a F C t) := by
  let H := fun t => (F.direct t * C)⁻¹ * C
  have hd : (F.direct 0 * C).det ≠ 0 := by simpa using hc
  have h₀ : H 0 = 1 := by simp [H, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc)]
  have ha : AnalyticAt ℂ H 0 :=
    (LogDegree.analytic_inverse (F.analytic.fun_mul analyticAt_const) hd).fun_mul analyticAt_const
  have ht : Tendsto H (𝓝 0) (𝓝 1) := h₀ ▸ ha.continuousAt.tendsto
  filter_upwards [F.direct_eq, ht.eventually (LowerGauge.eventually_sliceCoordinates a (C := 1) (by simp))]
    with t ht hk
  have hL := mul_det ht.1 hc
  refine ⟨hk.1, hk.2.1, (step_eq_iff (mul_det hL hk.1)).mp fun p => ?_⟩
  have he : step a (coordinates a F C t) p = step a (H t) p := by simpa only [one_mul] using hk.2.2 p
  change step a ((F.direct t * C) * coordinates a F C t) p = _
  rw [step_mul, he, ← step_mul, show (F.direct t * C) * H t = C from
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hL), (step_eq_iff hc).mpr h p]

namespace Generic
variable {σ : ℂ ≃+* ℂ} {y : ℂ}

private def Entries {I : Type} (σ : ℂ ≃+* ℂ) (u v : ℂ → I → ℂ) (U W : ℂ → Mat r) : Prop :=
  ∀ i j, RationalPair σ u v (fun t => U t i j) (fun t => W t i j)

section
variable {I : Type} {u v : ℂ → I → ℂ} {U W Z T : ℂ → Mat r}

private theorem pair_mul (h : Entries σ u v U W) (k : Entries σ u v Z T) :
    Entries σ u v (fun t => U t * Z t) (fun t => W t * T t) :=
  fun i j => RationalPair.sum Finset.univ _ _ fun l _ => (h i l).mul (k l j)

private theorem pair_inv (h : Entries σ u v U W) (hl : (U 0).det ≠ 0) (hr : (W 0).det ≠ 0) :
    Entries σ u v (fun t => (U t)⁻¹) (fun t => (W t)⁻¹) := by
  let X : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) ℚ) := fun i j => MvPolynomial.X (i, j)
  let e := fun L : Mat r => (MvPolynomial.aeval (R := ℚ) (fun i : Fin r × Fin r => L i.1 i.2)).toRingHom
  have he L : (e L).mapMatrix X = L := by ext i j; exact MvPolynomial.aeval_X _ _
  have hp (p : MvPolynomial (Fin r × Fin r) ℚ) :
      RationalPair σ u v (fun t => e (U t) p) (fun t => e (W t) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa [e] using RationalPair.const (σ := σ) (x := u) (y := v) (c : ℂ)
    | add p q ih ik => simpa only [map_add] using ih.add ik
    | mul_X p i ih => simpa [e] using ih.mul (h i.1 i.2)
  have hf L : e L X.det = L.det := by rw [RingHom.map_det, he]
  have hg L : (e L).mapMatrix X.adjugate = L.adjugate := by rw [RingHom.map_adjugate, he]
  have hh := hp X.det
  simp only [hf] at hh
  intro i j
  have hj : RationalPair σ u v (fun t => (U t).adjugate i j) (fun t => (W t).adjugate i j) := by
    simp_rw [← hg]
    exact hp _
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using (hh.inv hl hr).mul hj

private theorem pair_slice (h : Entries σ u v U W) (hl : U 0 = 1) (hr : W 0 = 1) :
    Entries σ u v (fun t => LowerGauge.sliceCoordinates a 1 (U t))
      (fun t => LowerGauge.sliceCoordinates a 1 (W t)) := by
  simp only [LowerGauge.sliceCoordinates, inv_one, one_mul]
  apply pair_inv _ (by simp [hl]) (by simp [hr])
  intro i j
  let L : (ℂ → Mat r) → ℂ → Mat r := fun F t k l => if a i < a l then F t k l else (1 : Mat r) k l
  have he (F) (hF : F 0 = 1) : L F 0 = 1 := by ext; simp [L, hF]
  have hg : Entries σ u v (L U) (L W) := by
    intro k l
    by_cases ha : a i < a l
    · simpa [L, ha] using h k l
    by_cases hh : k = l
    · simpa [L, ha, hh] using RationalPair.const (σ := σ) (x := u) (y := v) 1
    · simpa [L, ha, hh] using RationalPair.const (σ := σ) (x := u) (y := v) 0
  exact pair_inv hg (by simp [he U hl]) (by simp [he W hr]) i j

end

/-- In any adapted bases, the flag coordinates are paired rational expressions
in the normalized solutions. A conjugate ODE then compares every derivative. -/
theorem coordinates_pair (a : Fin r → ℤ) (F : Flow A x) (G : Flow B y)
    (hc : C.det ≠ 0) (i j : Fin r) :
    RationalPair σ F.state G.state (fun t => coordinates a F C t i j)
      (fun t => coordinates a G (C.map σ) t i j) := by
  have hm : Entries σ F.state G.state (fun _ => C) (fun _ => C.map σ) :=
    fun k l => RationalPair.const _
  have hn : Entries σ F.state G.state F.direct G.direct := fun k l => RationalPair.coord (some (true, k, l))
  have hd := map_det (σ := σ) hc
  have hi := pair_inv (pair_mul hn hm) (by simpa using hc) (by simpa using hd)
  have hs := pair_slice (a := a) (pair_mul hi hm)
    (by simp [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc)])
    (by simp [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)])
  exact hs i j

end Generic

theorem coordinates_pair (a : Fin r → ℤ) {F : Flow A x} {G : Flow B x}
    (h : ConjugateODE σ.toRingEquiv F.state G.state) (hc : C.det ≠ 0) (i j : Fin r) :
    GermPair σ (fun t => coordinates a F C t i j) (fun t => coordinates a G (C.map σ) t i j) :=
  (Generic.coordinates_pair (σ := σ.toRingEquiv) a F G hc i j).germPair h

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Comparing a flat bilinear operation at ordinary points

In native markings centered at the points, the change to a rational
frame preserves the operation. A horizontal solution carries its
structure constants at the center to the structure constants at
nearby arguments.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian FilteredLine LineJet PlaneVariation Matrix Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {σ : ArithmeticAut} {C D : Mat r} {J K : Operation r}

def product (J : Operation r) (u v : Vec r) := (J u).mulVec v

namespace Generic
variable {σ : ℂ ≃+* ℂ}

def actedProduct (σ : ℂ ≃+* ℂ) (J : Operation r) (u v : Vec r) :=
  σ ∘ product J (σ.symm ∘ u) (σ.symm ∘ v)

/-- The semilinear map with matrix C preserves the specified product. -/
def Intertwines (σ : ℂ ≃+* ℂ) (J K : Operation r) (C : Mat r) : Prop :=
  ∀ u v, C.mulVec (σ ∘ (J u).mulVec v) = (K (C.mulVec (σ ∘ u))).mulVec (C.mulVec (σ ∘ v))

private theorem undo (σ : ℂ ≃+* ℂ) (v : Vec r) : σ.symm ∘ (σ ∘ v) = v :=
  funext fun i => σ.symm_apply_apply (v i)

theorem intertwines_iff : Intertwines σ J K C ↔ BracketMap C (actedProduct σ J) (product K) := by
  constructor
  · intro h u v
    have he (w : Vec r) : σ ∘ (σ.symm ∘ w) = w := undo σ.symm w
    simpa only [actedProduct,product,he] using h (σ.symm ∘ u) (σ.symm ∘ v)
  intro h u v
  simpa only [actedProduct,product,undo] using h (σ ∘ u) (σ ∘ v)

theorem map_mul_mat (σ : ℂ ≃+* ℂ) (C D : Mat r) : (C * D).map σ = C.map σ * D.map σ :=
  map_mul σ.toRingHom.mapMatrix C D

private theorem bracket_acted (A : FilteredLine.Data r) (σ : ℂ ≃+* ℂ) (z : ℂ) (u v : Vec r) :
    bracket (genericAct A σ) (σ z) (σ ∘ u) (σ ∘ v) = σ ∘ bracket A z u v := by
  have he (k) : genericAct A σ (some k) (σ z) = (A (some k) z).map σ := by
    change (A (some k) (σ.symm (σ z))).map σ = _
    rw [σ.symm_apply_apply]
  funext k
  simp only [bracket,he,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec,Matrix.map_apply,dotProduct,map_sum,map_mul]

end Generic

def actedProduct (σ : ArithmeticAut) (J : Operation r) (u v : Vec r) :=
  σ ∘ product J (σ.symm ∘ u) (σ.symm ∘ v)

/-- The semilinear map with matrix C transports the operation J to K. -/
def Intertwines (σ : ArithmeticAut) (J K : Operation r) (C : Mat r) : Prop :=
  ∀ u v, C.mulVec (σ ∘ (J u).mulVec v) = (K (C.mulVec (σ ∘ u))).mulVec (C.mulVec (σ ∘ v))

theorem intertwines_iff : Intertwines σ J K C ↔ BracketMap C (actedProduct σ J) (product K) :=
  Generic.intertwines_iff (σ := σ.toRingEquiv)

theorem map_mul_mat (σ : ArithmeticAut) (C D : Mat r) : (C * D).map σ = C.map σ * D.map σ :=
  Generic.map_mul_mat σ.toRingEquiv C D

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ} {f : ℂ → X}
  {V : Variation M r} {hf : Curve M P f} {x : ℂ}

open Metric in
private theorem reached (hf : Curve M P f) {z : ℂ} (hz : z ∉ P) :
    ∀ᶠ t in 𝓝 z, ∃ γ : Path (M.point (f z)) (M.point (f t)),
      (V.transportChange γ).l = V.nativeBasis f (f z) t := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ((V.nativeChart_open hf (f z)).mem_nhds ⟨hz, V.covers _⟩)
  have hc : ContinuousOn (M.point ∘ f) (ball z r) := fun u hu => (hf u (h hu).1).continuousAt.continuousWithinAt
  have h₀ : z ∈ ball z r := mem_ball_self hr
  filter_upwards [ball_mem_nhds z hr] with t ht
  obtain ⟨γ, hγ⟩ := (((convex_ball z r).isPathConnected ⟨z, h₀⟩).joinedIn z h₀ t ht).map_continuousOn hc
  change Path (M.point (f z)) (M.point (f t)) at γ
  have hs : ∀ s, M.value (γ s) ∈ V.patch (f z) := by
    intro s
    obtain ⟨u, hu, he⟩ := hγ s
    exact (congrArg (fun y => M.value y ∈ V.patch (f z)) he).mp (h hu).2
  have he := V.transportChange_in γ hs (V.covers _) (h ht).2
  change V.transportChange γ = V.transition (V.covers _) (h ht).2 * V.transition (V.covers _) (V.covers _) at he
  rw [V.transition_self, mul_one] at he
  refine ⟨γ, ?_⟩
  rw [he]
  exact (Matrix.inv_eq_right_inv (V.transition (h ht).2 (V.covers _)).lv).symm

variable (F : Global V hf) (J : Operation r)

theorem regular_data (hJ : J.Flat V) : RationalInParameter P (F.operationData J) := by
  rintro (_ | i)
  · exact F.regular
  exact F.regular_transformed J _ hJ

theorem native_fundamental (hx : x ∉ P) :
    ∀ᶠ t in 𝓝 x, DiskFlow.Fundamental (F.operationData J none) (F.C (f x)) t := by
  have hi : x ∈ V.nativeChart P f (f x) := ⟨hx, V.covers _⟩
  exact ((V.nativeChart_open hf _).eventually_mem hi).mono fun t ht => ⟨F.C_det ht, F.equation ht⟩

theorem native_product (hJ : J.Flat V) (hx : x ∉ P) :
    ∀ᶠ t in 𝓝 x, BracketMap (F.C (f x) t) (product J) (bracket (F.operationData J) t) := by
  filter_upwards [native_fundamental F J hx, reached (V := V) hf hx] with t ht hγ
  obtain ⟨γ, hγ⟩ := hγ
  let L := F.C (f x) t
  have he (i) : F.operationData J (some i) t = J.transform L (Pi.single i 1) := by
    change _ = J.transform ((F.F t)⁻¹ * V.nativeBasis f (f x) t) _
    rw [← hγ, J.transform_mul (hJ γ)]
    rfl
  have hd (w : Vec r) : L⁻¹.mulVec (L.mulVec w) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.1), one_mulVec]
  intro u v
  change L.mulVec (product J u v) = bracket (F.operationData J) t (L.mulVec u) (L.mulVec v)
  simp only [bracket, he, ← J.transformed_sum, hd, product]

namespace Generic
variable {y : ℂ}

theorem acted_product (σ : ℂ ≃+* ℂ) (hJ : J.Flat V) (hx : x ∉ P) (hq : σ x = y) :
    BracketMap ((F.C (f x) x).map σ) (actedProduct σ J) (bracket (genericAct (F.operationData J) σ) y) := by
  let L := F.C (f x) x
  have he (w : Vec r) : (L.map σ).mulVec (σ ∘ w) = σ ∘ L.mulVec w :=
    funext fun i => (σ.toRingHom.map_mulVec L w i).symm
  have hs : Function.Surjective (fun w : Vec r => σ ∘ w) := fun w => ⟨σ.symm ∘ w,undo σ.symm w⟩
  intro u v
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  have ht := bracket_acted (F.operationData J) σ x (L.mulVec u) (L.mulVec v)
  rw [hq] at ht
  rw [actedProduct,undo,undo,he,he,he,ht,(native_product F J hJ hx).self_of_nhds]

end Generic

theorem acted_product (σ : ArithmeticAut) (hJ : J.Flat V) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    BracketMap ((F.C (f x) x).map σ) (actedProduct σ J) (bracket (act (F.operationData J) σ) x) :=
  Generic.acted_product F J σ.toRingEquiv hJ hx (σ.fix hq)

theorem native_flat (hJ : J.Flat V) (hx : x ∉ P) (U : Flow (F.operationData J) x) : U.Flat := by
  have hm := native_product F J hJ hx
  have hn := native_fundamental F J hx
  filter_upwards [hm, U.normalized hn] with t ht he
  rw [he]
  exact ht.mul (hm.self_of_nhds.inv hn.self_of_nhds.1)

theorem adapted_iff (hF : F.Adapted) {z : X} (hz : x ∈ V.nativeChart P f z) (hC : C.det ≠ 0) :
    (∀ p, step V.label C p = step V.label (V.H z (f x)) p) ↔ upper V.label (F.C z x * C) := by
  rw [← step_eq_iff (mul_det (F.C_det hz) hC)]
  have he (p) : step V.label (F.C z x * V.H z (f x)) p = step V.label 1 p := by
    rw [F.H_native hz.2, hF x hz.1]
  constructor
  · intro h p
    rw [step_mul, h, ← step_mul, he]
  exact fun h p => step_cancel (F.C_det hz) ((h p).trans (he p).symm)

theorem chart_encodes (hF : F.Adapted) (hx : x ∉ P) (U : Flow (F.operationData J) x)
    {B : ℂ → Mat r} (hB : Chart V (f x) (fun t => f (x + t)) C B) :
    ∀ᶠ t in 𝓝 0, Encodes V.label (U.direct t * (F.C (f x) x * C)) (B t) := by
  have hi : x ∈ V.nativeChart P f (f x) := ⟨hx, V.covers _⟩
  have he := U.normalized (native_fundamental F J hx)
  filter_upwards [(translate x).eventually he, (translate x).eventually
    ((V.nativeChart_open hf _).eventually_mem hi), hB.flags] with t ht hg hk
  refine ⟨hk.1, hk.2.1, ?_⟩
  simp only [Flow.direct, ht, mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (F.C_det hi))]
  exact (adapted_iff F hF hg (mul_det hB.basis hk.1)).mp hk.2.2

end
end ZilberPink.Coordinates.FlagJets.Recenter
