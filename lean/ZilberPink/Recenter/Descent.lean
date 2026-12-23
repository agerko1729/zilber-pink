import ZilberPink.Recenter.Measurements
import ZilberPink.Recenter.Adapted
import ZilberPink.Recenter.Invisible
import ZilberPink.Recenter.Curves
import ZilberPink.Recenter.Samples
import ZilberPink.Recenter.Adjacent
import ZilberPink.PermutedSpinInduction

/-!
# Local filtered Lie descent on principal affine opens
-/

/-!
## Recovering a filtered frame from the infinitesimal action

Use a fixed frame on the invisible part and the induced actions on
the determinant lines for its complement. The latter measurements
do not depend on the scalar ambiguities of the projective frames.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Filter Set HodgeMinors AffinePrincipal PlaneVariation
open scoped Topology
noncomputable section
variable {d r m : ℕ} {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) r}
    {F : Vec d → Mat r} {J : Operation r} {P W : Mat r}

private theorem flag_germ_of_action {A : Mat r}
    (ht : ∀ j : Fin r, ∃ (k : ℕ) (e : Rows r k), Select V.label (V.label j) e ∧
      supports V e x x (action k A).mulVecLin.ker) : V.FlatFlagGerm x x A := by
  choose b e he hh using ht
  apply (V.flatFlagGerm_iff _ _ _).mpr
  filter_upwards [eventually_all.mpr hh, ((model p).eventually_point_iff x _).mpr (V.openPatch x x (V.covers x))]
    with y hy hp
  have hb := (V.polarized _ _ hp).basis
  apply (lowerCoordinates_eq_zero_iff _ _ _ (isUnit_iff_ne_zero.mpr hb)).mp
  funext ij
  exact (he ij.val.2).lower_zero hb (hy ij.val.2) (Finset.mem_filter.mp ij.property).2 le_rfl

variable (B : ∀ i : Fin r, StepFrame V x F (V.label i))

private abbrev Index := Fin r ⊕ (Σ i, Fin (B i).m × Fin (B i).m)

private def measurements (J : Operation r) (P W : Mat r) (t : Vec d) :
    Vec r →ₗ[ℂ] (Index B → ℂ) where
  toFun v := Sum.elim (W.mulVec v) fun a => (B a.1).measure t (J ((1-P).mulVec v)) a.2.1 a.2.2
  map_add' v w := by
    funext i
    cases i <;> simp [mulVec_add]
  map_smul' a v := by
    funext i
    cases i <;> simp [mulVec_smul]

private theorem injective_measurements (hp : p ≠ 0) (hP : P * P = P)
    (hJ : ∀ v, J v ∈ lie (V.algebraicMonodromy x))
    (hF : ∀ v, V.FlatFlagGerm x x (J v) → P.mulVec v = v)
    (hW : ∀ v, P.mulVec v = v → W.mulVec v = 0 → v = 0) :
    Function.Injective (measurements B J P W 0) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  change measurements B J P W 0 v = 0 at hv
  let u := (1-P).mulVec v
  have hf : V.FlatFlagGerm x x (J u) := by
    apply flag_germ_of_action
    intro i
    refine ⟨_, (B i).e, (B i).select, (B i).detects hp (hJ _) ?_⟩
    ext j k
    exact congrFun hv (.inr ⟨i, j, k⟩)
  have hu : u = 0 := by
    rw [← hF _ hf, show u = (1-P).mulVec v from rfl, mulVec_mulVec,
      mul_sub, mul_one, hP, sub_self, zero_mulVec]
  have he : P.mulVec v = v := by
    unfold u at hu
    rwa [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm] at hu
  exact hW v he (funext fun i => congrFun hv (.inl i))

private theorem apply_conjugate (σ : ArithmeticAut) (A : Mat r) (v : Vec r) :
    (A.map σ).mulVec (σ ∘ v) = σ ∘ A.mulVec v := by
  ext
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

private theorem projected_action {σ : ArithmeticAut} {E T : Mat r}
    (hp : P * E = E * P.map σ) (ht : (1-P)*T = (1-P)*E) (v : Vec r) :
    (1-P).mulVec (T.mulVec (σ ∘ v)) = E.mulVec (σ ∘ (1-P).mulVec v) := by
  rw [mulVec_mulVec, ht, sub_mul, one_mul, hp, sub_mulVec, ← mulVec_mulVec, apply_conjugate,
    sub_mulVec, one_mulVec, ← mulVec_sub]
  congr 1
  exact funext fun i => (map_sub σ _ _).symm

/-- The correction on the invisible ideal commutes with transport.
We may therefore use the same corrected comparison in every chart. -/
private theorem remark_correct {V : Variation (model p) r} {y : part p}
    (hx : y ∈ V.patch x) (Q : part p → Mat r)
    (he : Q x * mark V x y y = mark V x y y * Q y) (E : Mat r) :
    remark V x y (Q y + (1-Q y)*E) = Q x + (1-Q x)*remark V x y E := by
  have hv : mark V x y y * mark V y x y = 1 := (V.transition hx (V.covers y)).lv
  have hg : mark V x y y * (1-Q y) = (1-Q x)*mark V x y y := by
    rw [mul_sub, sub_mul, mul_one, one_mul, he]
  unfold remark
  rw [mul_add, add_mul, ←he, mul_assoc (Q x), hv, mul_one, ←mul_assoc _ (1-Q y), hg]
  simp only [mul_assoc]

theorem compared_frame_of_projection (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    (hJ : J.Flat V) {f : part p → ArithmeticAut → Mat r}
    (h : ∀ y (σ : ArithmeticAut), σ ∘ (back p y).val = (back p y).val →
      (f y σ).det ≠ 0 ∧ Intertwines σ J J (f y σ) ∧ Matches V y V y σ (f y σ))
    (hA : ∀ v, J v ∈ lie (V.algebraicMonodromy x))
    (Q : part p → Mat r)
    (hq : ∀ (y : (obj p hp).X) (g : Path ((obj p hp).M.point y) ((obj p hp).M.point x)),
      Q x * (V.transportChange g).l = (V.transportChange g).l * Q y)
    (hP : Q x*Q x = Q x) (hF : ∀ v, V.FlatFlagGerm x x (J v) → (Q x).mulVec v = v)
    (ht : (obj p hp).M.Near x (fun y =>
      ∀ (σ : ArithmeticAut) (E : Mat r), E.det ≠ 0 → Intertwines σ J J E →
        (∀ q, step V.label (V.H x y) q = step V.label (E * (V.H x y).map σ) q) →
        Q x*E = E*(Q x).map σ ∧
        let T := Q x + (1-Q x)*E
        T.det ≠ 0 ∧ Intertwines σ J J T ∧ (1-Q x)*T = (1-Q x)*E ∧ Q x*T = (Q x).map σ ∧
          ∀ q, step V.label (V.H x y) q = step V.label (T * (V.H x y).map σ) q)) :
    ∃ A, ComparedFrame (hp := hp) V J (fun y σ => Q y + (1-Q y)*f y σ) x A := by
  classical
  let P := Q x
  let W := P
  have hW (v : Vec r) (hv : P.mulVec v = v) (he : W.mulVec v = 0) : v = 0 := hv.symm.trans he
  obtain ⟨F, ha⟩ := V.transversality x d (shift x) (plot_shift x)
    ((near_iff_shift x _).mp (V.openPatch x x (V.covers x)))
  let B := fun i => Classical.choice (StepFrame.exists_gauge (V.label i) ha.analytic ha.flags)
  let C := measurements B J P W
  have hc (v i) : AnalyticAt ℂ (fun t => C t v i) 0 := by
    rcases i with i | ⟨l, i, j⟩
    · exact analyticAt_const
    exact (B l).analytic_measure ha.analytic _ i j
  apply compared_frame_of_measurements hp V x C hc (injective_measurements B hp hP hA hF hW)
  have hpair := eventually_all.mpr (fun i => (B i).pair hp ha.analytic)
  have hconn := (near_iff_shift x _).mp (V.open_connectedPatch (obj p hp).smooth x x (V.mem_connectedPatch x))
  filter_upwards [hconn, nearby_covariance hp V x hJ h, (near_iff_shift x _).mp ht,
    ha.flags.eventually_nhds, hpair] with t hx hh ht' hf hp' σ hσ
  let y := shift x t
  let E := remark V x y (f y σ)
  let T := P + (1-P)*E
  obtain ⟨hd, he, heq, G, H, hg, hh', hfl, hj⟩ := hh σ hσ
  obtain ⟨hproj, _, hbracket, hT, hWT, hflags⟩ := ht' σ E hd he heq
  obtain ⟨γ, hγ⟩ := V.exists_transition_path hx (V.mem_connectedPatch y)
  have hm := hq y γ
  rw [hγ] at hm
  have heT : remark V x y (Q y + (1-Q y)*f y σ) = T :=
    remark_correct (V.connectedPatch_subset _ hx) Q hm (f y σ)
  dsimp only
  rw [heT]
  have hsteps : StepComparison V.label (fun s => F (t+s)) G H σ E := by
    refine ⟨hd, fun i j => ⟨hg i j, hh' i j, fun w n => hj w i j n⟩, ?_⟩
    have hlim : Tendsto (fun s => t+s) (𝓝 0) (𝓝 t) := by
      simpa only [add_zero] using (show Continuous (fun s : Vec d => t+s) from continuous_const.add continuous_id).tendsto 0
    filter_upwards [hlim.eventually hf, hfl] with u hu hu'
    exact ⟨hu.1, hu'.1, hu'.2.1, fun q => ⟨(hu'.2.2 q).1.trans (hu.2 q).symm, (hu'.2.2 q).2⟩⟩
  refine ⟨hbracket, hflags, fun v i => ?_⟩
  rcases i with i | ⟨l, i, j⟩
  · have hwt : W.mulVec (T.mulVec (σ ∘ v)) = σ ∘ W.mulVec v := by
      rw [mulVec_mulVec, hWT, apply_conjugate]
    exact Normalize.Pair.const (congrFun hwt i).symm
  let a := (1-P).mulVec v
  let b := (1-P).mulVec (T.mulVec (σ ∘ v))
  have hd' : J b * E = E * (J a).map σ := by
    rw [show b = E.mulVec (σ ∘ a) from projected_action hproj hT v]
    exact he.adjoint a
  exact hp' l σ E G H hsteps _ _ (hA a) hd' i j

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic transition matrices on analytic overlaps

All charts use the same comparison in the native marking of a
point. Conjugation by the integral transition identifies the two
comparisons. The comparison therefore cancels in the change of
frame. This argument is pointwise for every automorphism fixing
the coordinates of that point.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter PlaneVariation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
   {V : Variation (obj p hp).M r} {J : Operation r}
   {A : part p → Vec d → Mat r} {f : part p → ArithmeticAut → Mat r}

/-- Transition from de Rham frame z to de Rham frame x at y. -/
def frameChange (V : Variation (model p) r) (A : part p → Vec d → Mat r) (x z y : part p) : Mat r :=
  (A x (difference x y))⁻¹ * mark V x z y * A z (difference z y)

private theorem mark_mul (V : Variation (model p) r) {x z u y : part p}
    (hx : y ∈ V.patch x) (hz : y ∈ V.patch z) (hu : y ∈ V.patch u) :
    mark V x z y * mark V z u y = mark V x u y := by
  unfold mark
  rw [← Matrix.map_mul, V.cocycle x z u y hx hz hu]

private theorem remark_mul (V : Variation (model p) r) {x z y : part p}
    (hx : y ∈ V.patch x) (hz : y ∈ V.patch z) (E : Mat r) :
    remark V x y E * mark V x z y = mark V x z y * remark V z y E := by
  unfold remark
  rw [mul_assoc, mark_mul V (V.covers y) hx hz, ← mul_assoc (mark V x z y),
    ← mul_assoc (mark V x z y), mark_mul V hx hz (V.covers y)]

private theorem fixed_change {σ : ArithmeticAut} {a b E F T : Mat r}
    (ha : a.det ≠ 0) (ha' : a = E * a.map σ) (hb : b = F * b.map σ)
    (ht : T.map σ = T) (he : E*T = T*F) :
    (a⁻¹*T*b).map σ = a⁻¹*T*b := by
  let D := a⁻¹*T*b
  have h : a*D = T*b := by
    simp only [D, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ha)]
  have h' : a * D.map σ = T*b := by
    rw [ha', mul_assoc, ← map_mul_mat, h, map_mul_mat, ht, ← mul_assoc, he, mul_assoc, ← hb]
  exact ((isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr ha)).mul_left_cancel (h'.trans h.symm)

private def goodFrame (V : Variation (model p) r) (f : part p → ArithmeticAut → Mat r)
    (x : part p) (A : Vec d → Mat r) (y : part p) : Prop :=
  y ∈ V.patch x ∧ (A (difference x y)).det ≠ 0 ∧
    (∀ i j, AnalyticAt ℂ (fun t => A t i j) (difference x y)) ∧
    ∀ σ : ArithmeticAut, σ ∘ (back p y).val = (back p y).val →
      A (difference x y) = remark V x y (f y σ) * (A (difference x y)).map σ

private theorem ComparedFrame.near_good {x : part p} {B : Vec d → Mat r}
    (h : ComparedFrame (hp := hp) V J f x B) : (model p).Near x (goodFrame V f x B) := by
  rw [near_iff_shift]
  have ha := eventually_all.mpr (fun i => eventually_all.mpr (fun j => (h.analytic i j).eventually_analyticAt))
  filter_upwards [(near_iff_shift x _).mp (V.openPatch x x (V.covers x)),
    (analytic_det_frame h.analytic).continuousAt.eventually_ne h.det, ha, h.comparison, back_shift x]
    with t hV hd ht hc he
  have hdiff : difference x (shift x t) = t := by rw [difference, he, add_sub_cancel_left]
  unfold goodFrame
  rw [hdiff, he]
  exact ⟨hV, hd, ht, hc⟩

private theorem change_fixed {x z y : part p} {σ : ArithmeticAut}
    (hx : goodFrame V f x (A x) y) (hz : goodFrame V f z (A z) y)
    (hσ : σ ∘ (back p y).val = (back p y).val) :
    (frameChange V A x z y).map σ = frameChange V A x z y := by
  have h : (mark V x z y).map σ = mark V x z y := by
    ext i j
    exact map_intCast σ _
  exact fixed_change hx.2.1 (hx.2.2.2 σ hσ) (hz.2.2.2 σ hσ) h
    (remark_mul V hx.1 hz.1 (f y σ))

private theorem change_regular {x z y : part p}
    (hx : (model p).Near y (goodFrame V f x (A x)))
    (hz : (model p).Near y (goodFrame V f z (A z))) (i j : Fin r) :
    RegularOverAlgebraics (fun t => (back p y).val+t)
      (fun t => frameChange V A x z (shift y t) i j) := by
  let B := fun (u : part p) (t : Vec d) => A u (difference u y + t)
  have ha (u : part p) (hu : goodFrame V f u (A u) y) (k l : Fin r) :
      AnalyticAt ℂ (fun t => B u t k l) 0 :=
    (hu.2.2.1 k l).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hn : (B x 0).det ≠ 0 := by simpa only [B, add_zero] using hx.self.2.1
  let T := mark V x z y
  let F := fun t => (B x t)⁻¹ * T * B z t
  have hF : AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (analytic_mul_frame (analytic_inverse_frame (ha x hx.self) hn)
      (B := fun _ => T) (fun _ _ => analyticAt_const)) (ha z hz.self) i j
  have he : ∀ᶠ t in 𝓝 0, F t = frameChange V A x z (shift y t) := by
    filter_upwards [(near_iff_shift y _).mp (V.locallyConstant x z y hx.self.1 hz.self.1),
      back_shift y] with t hv ht
    have h (u : part p) : difference u (shift y t) = difference u y + t := by
      unfold difference
      rw [ht]
      abel
    simp only [F, frameChange, h, B, T, mark, hv]
  have hreg : RegularOverAlgebraics (fun t => (back p y).val+t) (fun t => F t i j) := by
    apply regular_offset hF
    filter_upwards [he, (near_iff_shift y _).mp hx, (near_iff_shift y _).mp hz, back_shift y]
      with t ht hxt hzt heq σ hσ
    rw [ht]
    exact congrArg (fun T : Mat r => T i j)
      (change_fixed (hp := hp) hxt hzt (σ := σ) (by rw [heq, hσ]))
  exact hreg.congr (he.mono fun t ht => congrArg (fun T : Mat r => T i j) ht)

/-- A classical open cover by framed neighborhoods. The filtration,
connection and bracket are regular over the algebraic numbers as
germs at each center. So are the changes on every overlap, and
these changes obey the cocycle law. -/
structure ArithmeticLieAtlas (V : Variation (obj p hp).M r) (J : Operation r) where
  /-- Here the argument of a frame is displacement from its center. -/
  A : part p → Vec d → Mat r
  U : part p → Set (part p)
  center : ∀ x, x ∈ U x
  isOpen : ∀ x y, y ∈ U x → (model p).Near y (fun t => t ∈ U x)
  patch : ∀ x (m : ℕ) (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m),
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ RegularBracket D J ∧
      ∀ t, D.c t = (A x (difference x (L.g t)))⁻¹
  frame : ∀ x y, y ∈ U x → y ∈ V.patch x ∧ (A x (difference x y)).det ≠ 0 ∧
    ∀ i j, AnalyticAt ℂ (fun t => A x t i j) (difference x y)
  change : ∀ x z y, y ∈ U x → y ∈ U z → ∀ i j,
    RegularOverAlgebraics (fun t => (back p y).val+t)
      (fun t => frameChange V A x z (shift y t) i j)
  identity : ∀ x y, y ∈ U x → frameChange V A x x y = 1
  cocycle : ∀ x z u y, y ∈ U x → y ∈ U z → y ∈ U u →
    frameChange V A x z y * frameChange V A z u y = frameChange V A x u y

theorem atlas_of_frames (h : ∀ x, ComparedFrame (hp := hp) V J f x (A x)) :
    Nonempty (ArithmeticLieAtlas (hp := hp) V J) := by
  let U := fun x => {y | (model p).Near y (goodFrame V f x (A x))}
  have hy {x y} (he : y ∈ U x) : goodFrame V f x (A x) y := he.self
  refine ⟨⟨A, U, fun x => (h x).near_good, ?_, fun x => (h x).patch,
    fun _ _ ht => ⟨(hy ht).1, (hy ht).2.1, (hy ht).2.2.1⟩, ?_, ?_, ?_⟩⟩
  · intro x y ht
    let M := model p
    apply (M.eventually_point_iff y _).mp
    filter_upwards [((M.eventually_point_iff y _).mpr ht).eventually_nhds] with t ht
    exact (M.eventually_point_iff (M.value t) _).mp (by simpa using ht)
  · intro x z y hx hz i j
    exact change_regular (hp := hp) hx hz i j
  · intro x y hx
    have ht : mark V x x y = 1 := congrArg RationalChange.l (V.transition_self (hy hx).1)
    rw [frameChange, ht, mul_one, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hy hx).2.1)]
  intro x z u y hx hz hu
  unfold frameChange
  rw [mul_assoc, mul_assoc ((A z (difference z y))⁻¹),
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hy hz).2.1),
    mul_assoc, ← mul_assoc (mark V x z y), mark_mul V (hy hx).1 (hy hz).1 (hy hu).1, mul_assoc]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Global comparison from a local arithmetic patch

Restrict the patch to a determining arc through an algebraic center.
The arithmetic connection and flag equations fix the jets in the
central de Rham frame. Normalizing the flag in the initial adapted
basis preserves that property. Its change from the de Rham basis
is itself algebraic, so the same basis compares the operation.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix Filter AffinePrincipal PlaneVariation Adjacent
open scoped Topology Matrix.Norms.Elementwise
open private positions alongPlot along_properties chart_link from ZilberPink.Recenter.Adjacent
open private of_fixed from ZilberPink.Recenter.Samples
noncomputable section

variable {r : ℕ} {σ : ArithmeticAut}

private theorem link_const {A : Mat r} (h : A.map σ = A) : Link σ (fun _ => A) (fun _ => A) := by
  intro i j n
  have ht := FrameConjugate.Related.const (σ := σ.toRingEquiv) (n := n) (A i j)
  change FrameConjugate.Related _ _ _ (fun _ => (A.map σ) i j) at ht
  rwa [h] at ht

private theorem link_slice {G : ℂ → Mat r} (a : Fin r → ℤ) (h : Link σ G G) (h₀ : G 0 = 1) :
    let F := fun t => LowerGauge.sliceCoordinates a 1 (G t)
    Link σ F F := by
  simp only [LowerGauge.sliceCoordinates, inv_one, one_mul]
  apply Link.inv _ (by simp [h₀])
  intro i j
  let A : ℂ → Mat r := fun t k l => if a i < a l then G t k l else (1 : Mat r) k l
  have ha : A 0 = 1 := by ext; simp [A, h₀]
  have hh : Link σ A A := by
    intro k l
    by_cases hl : a i < a l
    · simpa only [A, if_pos hl] using h k l
    simpa only [A, if_neg hl] using link_const (σ := σ) (A := (1 : Mat r)) (map_one σ.toRingHom.mapMatrix) k l
  exact hh.inv (by simp [ha]) i j

variable {d m : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {x : (obj p hp).X}
    {L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m}
    {V : Variation (obj p hp).M r} {J : Operation r}

private theorem patch_arc (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i))
    (D : V.ArithmeticPatch L) (hi : D.i = x) (N : ℕ) :
    ∃ G : ℂ → Mat r, G 0 = D.S 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ q, step V.label (G t) q = step V.label (V.H x (shift x (arc d N t))) q) ∧
      ∀ σ : ArithmeticAut, Link σ (fun t => D.c 0 * G t) (fun t => D.c 0 * G t) := by
  have ho := (positions hp L).self_of_nhds
  rw [L.center] at ho
  let u := alongPlot hp L N x
  obtain ⟨hu, hu₀, he⟩ := along_properties hp L ho N
  refine ⟨D.S ∘ u, congrArg D.S hu₀, ?_, ?_⟩
  · filter_upwards [(hu₀ ▸ hu.continuousAt.tendsto).eventually D.frame.flags, he] with t ht hv q
    have hs := ht.2 q
    rw [Function.comp_apply, hi, hv] at hs
    exact hs
  intro σ
  have ht := (eventual_link D.deRham (L.plot.analytic_chart L.chart.self_of_nhds) D.analytic D.invertible).self_of_nhds
  apply ht σ u u hu hu hu₀ hu₀
  have hj := L.chart.self_of_nhds
  rw [L.center] at hj
  have ha : (back p x).val = σ ∘ (back p x).val := funext fun i => (σ.fix (hx i)).symm
  intro j
  have hh := he.mono fun _ hv => congrArg (fun y => (obj p hp).M.chart L.j y j) hv.symm
  exact (chart_link hj σ ha N j).congr hh hh

/-- An arithmetic patch at one algebraic point gives algebraic jets
in its initial adapted basis, with algebraic change to the patch frame. -/
theorem jets_of_patch (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i))
    (D : V.ArithmeticPatch L) (hi : D.i = x) :
    (∀ σ : ArithmeticAut, (D.c 0 * D.S 0).map σ = D.c 0 * D.S 0) ∧
      ∃ F, Normalized V x (D.S 0) F ∧ AlgebraicJets F := by
  obtain ⟨N, _, hN⟩ := exists_order V.label p.totalDegree
  obtain ⟨G, h₀, hs, hg⟩ := patch_arc hx D hi N
  let C := D.S 0
  let A := D.c 0 * C
  let H := fun t => A⁻¹ * (D.c 0 * G t)
  have hc : C.det ≠ 0 := D.frame.flags.self_of_nhds.1
  have ha := mul_det D.invertible hc
  have hm (σ : ArithmeticAut) : A.map σ = A := by
    ext i j
    simpa only [iteratedDeriv_zero, h₀] using (hg σ i j).jet 0
  have hH : H 0 = 1 := by
    unfold H
    rw [h₀]
    exact A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha)
  have hlink (σ : ArithmeticAut) : Link σ H H :=
    ((link_const (hm σ)).inv ha).mul (hg σ)
  have he (t) : C * H t = G t := by
    simp only [H, A, Matrix.mul_inv_rev, mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc),
      nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr D.invertible)]
  obtain ⟨F, hF⟩ := exists_normalized V x hc (by simpa [h₀] using hs.self_of_nhds)
  have ht : Tendsto H (𝓝 0) (𝓝 1) := by
    have hh : ContinuousAt H 0 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (hlink 1 i j 0).first.continuousAt
    exact hH ▸ hh.tendsto
  have hf : F ∘ arc d N =ᶠ[𝓝 0] fun t => LowerGauge.sliceCoordinates V.label 1 (H t) := by
    filter_upwards [hs, (arc_tendsto d N).eventually hF.flags,
      ht.eventually (LowerGauge.eventually_sliceCoordinates V.label (C := 1) (by simp))]
      with t hu hw hy
    apply LowerGauge.eq_of_lower_step_eq hc hw.1 hy.1 hw.2.1 hy.2.1
    intro q
    rw [hw.2.2, ← hu, ← he, step_mul _ C (H t), step_mul _ C (LowerGauge.sliceCoordinates V.label 1 (H t))]
    congr 1
    simpa only [one_mul] using (hy.2.2 q).symm
  refine ⟨hm, F, hF, algebraicJets_of_sample hN hF ?_⟩
  rintro ⟨i, j, k⟩
  apply of_fixed
  intro σ
  have hh := hf.mono fun _ hv => congrArg (fun T : Mat r => T i j) hv.symm
  exact ((link_slice V.label (hlink σ) hH i j).congr hh hh).jet k.val

/-- The global comparison of the filtration and a flat operation follows
from one centered arithmetic patch in which the operation has algebraic
structure constants at the center. -/
theorem comparesWith_of_patch (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i))
    (hJ : J.Flat V) (D : V.ArithmeticPatch L) (hi : D.i = x)
    (hc : ∀ i j k, IsAlgebraic ℚ ((D.c 0 * J ((D.c 0)⁻¹.col i) * (D.c 0)⁻¹) j k)) :
    ComparesWith V J := by
  obtain ⟨hm, F, hF, hf⟩ := jets_of_patch hx D hi
  apply comparesWith_of_jets hF hx hf hJ
  intro σ
  let B := (D.c 0)⁻¹
  let A := D.c 0 * D.S 0
  have hB := inv_det D.invertible
  have hA := mul_det D.invertible hF.basis
  have he : D.S 0 = B * A := (nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr D.invertible)).symm
  have hh : A.map σ = A := hm σ
  rw [he, map_mul_mat, hh, Matrix.mul_inv_rev, mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hA)]
  apply (intertwines_iff_constants hB hB).mpr
  funext ⟨i, j, k⟩
  apply σ.fix
  change IsAlgebraic ℚ ((B⁻¹ * J (B.mulVec (Pi.single i 1)) * B) j k)
  rw [mulVec_single_one, show B⁻¹ = D.c 0 from nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr D.invertible)]
  exact hc i j k

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Moving a regular arithmetic patch to an algebraic center

A flat operation is unchanged by a change of marking realized by
parallel transport. Restrict to the connected patch to translate
both the arithmetic equations and the operation. Algebraic points
are dense on a principal open, even with complex defining polynomial.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix Filter AffinePrincipal PlaneVariation
open scoped Topology
open private chart_link from ZilberPink.Recenter.Adjacent
open private of_fixed from ZilberPink.Recenter.Samples
noncomputable section

variable {r m : ℕ} {J : Operation r}

private theorem bracket_remark (e : RationalChange r) (h : J.Invariant e) (C : Mat r) (i : Fin r) :
    (C * e.v) * J ((C * e.v)⁻¹.col i) * (C * e.v)⁻¹ = C * J (C⁻¹.col i) * C⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.vl,
    show (e.l * C⁻¹).col i = e.l.mulVec (C⁻¹.col i) from rfl]
  have he : e.v * J (e.l.mulVec (C⁻¹.col i)) * e.l = J (C⁻¹.col i) := by
    rw [mul_assoc, h, ← mul_assoc, e.vl, one_mul]
  rw [mul_assoc C, ← mul_assoc, mul_assoc C, he]

/-- A centered patch with regular operation yields centered patches
with regular operation at all sufficiently close points. -/
theorem RegularBracket.near {B : ModelObj} {x : B.X} {V : Variation B.M r}
    {L : B.M.ImmersedPlot (whole B.X) x m} {D : V.ArithmeticPatch L}
    (h : RegularBracket D J) (hJ : J.Flat V) (hi : D.i = x) :
    B.M.Near x (fun y => ∃ (K : B.M.ImmersedPlot (whole B.X) y m) (F : V.ArithmeticPatch K),
      F.i = y ∧ RegularBracket F J) := by
  have hr := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
    (h i j k).recenter
  have hq : Tendsto L.q (𝓝 (B.M.chart L.j x)) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto
  have hj : B.M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have lift {P : Vec B.n → Prop} (hp : ∀ᶠ w in 𝓝 (B.M.chart L.j x), P w) :
      B.M.Near x (fun y => P (B.M.chart L.j y)) := ⟨L.j, hj, _, hp, fun _ _ hy => hy⟩
  have hs := lift (L.analytic.eventually_analyticAt.and (hq.eventually (D.eventually_shift.and hr)))
  have hc := V.open_connectedPatch B.smooth D.i x (hi.symm ▸ V.mem_connectedPatch x)
  refine (hs.and (hc.and L.recovers.near)).mono ?_
  rintro y ⟨⟨ha, hd, hr⟩, hy, he⟩
  let v := L.q (B.M.chart L.j y)
  have hv : L.g v = y := (he.self (Set.mem_univ y)).2
  let K : B.M.ImmersedPlot (whole B.X) y m :=
    { j := L.j
      g := fun t => L.g (v + t)
      q := fun w => L.q w - v
      plot := ⟨L.j, hd.chart, hd.base⟩
      center := by rw [add_zero, hv]
      lands := .of_forall fun _ => Set.mem_univ _
      analytic := ha.fun_sub analyticAt_const
      origin := sub_self _
      recovers := he.mono fun _ hu hw => by simpa only [add_sub_cancel] using hu hw
      chart := hd.chart
      immersed := hd.immersed }
  let F : V.ArithmeticPatch K :=
    { i := D.i
      mem := V.connectedPatch_subset _ hy
      S := fun t => D.S (v + t)
      frame := hd.frame
      c := fun t => D.c (v + t)
      analytic := hd.analytic
      invertible := by simpa only [add_zero] using hd.invertible
      deRham := hd.deRham.some }
  obtain ⟨γ, hγ⟩ := V.exists_transition_path (V.mem_connectedPatch y) hy
  have he' : J.Invariant (V.transition (V.covers y) F.mem) := by
    have hu := hJ γ
    rwa [hγ] at hu
  refine ⟨K, F.remark, rfl, fun i j k => ?_⟩
  simp only [Variation.ArithmeticPatch.remark_c, bracket_remark _ he']
  exact hr i j k

variable {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {x : (obj p hp).X}
    {L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m}
    {V : Variation (obj p hp).M r}

private theorem near_algebraic {P : (obj p hp).X → Prop} (h : (obj p hp).M.Near x P) :
    ∃ y, (∀ i, IsAlgebraic ℚ ((back p y).val i)) ∧ P y := by
  let b := (back p x).val
  have ht : Tendsto (fun u : Vec d => u - b) (𝓝 b) (𝓝 0) := by
    have he : Continuous (fun u : Vec d => u - b) := continuous_id.sub continuous_const
    simpa only [sub_self] using he.tendsto b
  have hu := ht.eventually ((back_shift x).and ((near_iff_shift x _).mp h))
  obtain ⟨v, ⟨he, hv⟩, ha, _⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense b) _ hu
  have he' : (back p (shift x (v - b))).val = v := he.trans (add_sub_cancel b v)
  exact ⟨_, fun i => he'.symm ▸ ha i, hv⟩

/-- Regularity of the operation yields algebraic structure constants
in the de Rham frame at an algebraic center. -/
theorem RegularBracket.algebraic {D : V.ArithmeticPatch L} (hc : RegularBracket D J)
    (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i)) (i j k : Fin r) :
    IsAlgebraic ℚ ((D.c 0 * J ((D.c 0)⁻¹.col i) * (D.c 0)⁻¹) j k) := by
  apply of_fixed
  intro σ
  have ha : (back p x).val = σ ∘ (back p x).val := funext fun a => (σ.fix (hx a)).symm
  have hj := L.chart.self_of_nhds
  rw [L.center] at hj
  have he : (obj p hp).M.chart L.j x = σ ∘ (obj p hp).M.chart L.j x := by
    funext a
    simpa only [iteratedDeriv_zero, arc_zero, shift_zero, Function.comp_apply] using
      ((chart_link hj σ ha 1 a).jet 0).symm
  exact ((hc i j k).conjugate_near.self_of_nhds σ (by simpa only [Function.comp_apply, L.center] using he)).symm

/-- One regular arithmetic patch at any center of a principal open
suffices for global comparison of the flag and the operation. -/
theorem comparesWith_of_regular_patch (hJ : J.Flat V) (D : V.ArithmeticPatch L)
    (hi : D.i = x) (hc : RegularBracket D J) : ComparesWith V J := by
  obtain ⟨y, hy, K, F, hF, hJ'⟩ := near_algebraic (hp := hp) (hc.near (B := obj p hp) hJ hi)
  exact comparesWith_of_patch hy hJ F hF (hJ'.algebraic hy)

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Comparison and an arithmetic atlas for the moving Lie algebra

The cocycle is for changes of analytic frames. The conclusion
does not supply a Zariski cover or a Galois descent datum.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal PlaneVariation HodgeMinors
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z)

/-- Comparison on the principal open is equivalent to simultaneous
local descent on an analytic cover, with arithmetic transitions. -/
theorem moving_comparison_iff_atlas :
    ComparesWith D.moving.variation (D.E.adjointMap ℂ) ↔
      Nonempty (ArithmeticLieAtlas (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.stabilizers
    obtain ⟨P, _, _, ht, hl⟩ := D.flat_projection (B := obj p hp)
    let g := fun y σ => P y + (1-P y)*f y σ
    have hg (x : (obj p hp).X) :
        ∃ A, ComparedFrame (hp := hp) D.moving.variation (D.E.adjointMap ℂ) g x A := by
      obtain ⟨hP, hF, hnear⟩ := hl x
      exact compared_frame_of_projection hp D.moving.variation x D.flat_bracket hf
        (adjoint_at D x) P (ht x) hP hF hnear
    choose A hA using hg
    exact atlas_of_frames (hp := hp) hA
  rintro ⟨T⟩
  obtain ⟨L⟩ := (obj p hp).smooth.2.immersedPlot z
  obtain ⟨H, hi, hb, _⟩ := T.patch z _ L
  exact comparesWith_of_regular_patch (hp := hp) D.flat_bracket H hi hb

/-- One unfiltered arithmetic logarithmic realization on the indicated
punctured polynomial arc suffices on the whole principal open. Its
encoding order depends only on the initial rank and a degree bound. -/
theorem moving_atlas_of_arc (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      ∀ (r : ℕ), r ≤ R → ∀ (V : Variation (obj p hp).M r) (z : (obj p hp).X)
      (D : V.MonodromySplit (obj p hp).smooth z) (a : (obj p hp).X),
      (∀ i, IsAlgebraic ℚ ((back p a).val i)) → (∀ t ∈ punctures a N, IsAlgebraic ℚ t) →
      Fuchsian.ArithmeticConnection (D.moving.variation.pullback (regular_arcMap a N)) →
      Nonempty (ArithmeticLieAtlas (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) := by
  obtain ⟨N, hN, hu⟩ := moving_arc_criterion R b
  refine ⟨N, hN, fun d p hp hb r hr V z D a ha hP ht => ?_⟩
  exact (moving_comparison_iff_atlas D).mp ((hu d p hp hb r hr V z D a ha hP).1 ht)

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Local arithmetic descent at one point and at all points
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal PlaneVariation
noncomputable section
variable {d r m : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z x : (obj p hp).X}
  (D : V.MonodromySplit (obj p hp).smooth z)
  (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)

/-- One centered arithmetic Lie patch is equivalent to comparison
of the moving adjoint at all conjugate pairs in the principal open.
In particular, the right side is independent of the center and plot. -/
theorem moving_comparison_iff_patch :
    ComparesWith D.moving.variation (D.E.adjointMap ℂ) ↔
      ∃ H : D.moving.variation.ArithmeticPatch L, H.i = x ∧ RegularBracket H (D.E.adjointMap ℂ) := by
  constructor
  · intro h
    obtain ⟨T⟩ := (moving_comparison_iff_atlas D).mp h
    obtain ⟨H, hi, hj, _⟩ := T.patch x m L
    exact ⟨H, hi, hj⟩
  rintro ⟨H, hi, h⟩
  exact comparesWith_of_regular_patch (hp := hp) D.flat_bracket H hi h

/-- The existence of an analytic Lie atlas can be tested by finite data at any
algebraic center of the same base. The basis of the sample works
simultaneously for the bracket and the normalized flag jets. -/
theorem moving_atlas_iff_sample (a : (obj p hp).X) (ha : ∀ i, IsAlgebraic ℚ ((back p a).val i))
    {N : ℕ} (hN : Determines D.moving.variation.label p.totalDegree N) :
    Nonempty (ArithmeticLieAtlas (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) ↔
      ∃ C F, Normalized D.moving.variation a C F ∧
        (∀ i, IsAlgebraic ℚ (sample F N i)) ∧
        ∀ i, IsAlgebraic ℚ (constants (D.E.adjointMap ℂ) C C⁻¹ i) :=
  (moving_comparison_iff_atlas D).symm.trans
    (comparesWith_iff_sample _ a ha _ D.flat_bracket hN)

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic Lie patches with small monodromy or rational ternary ideals

The encoding arc retains the monodromy Lie algebra even if the base
point of the original splitting is transcendental. Rational simple
ideals of dimension three may be permuted by monodromy.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal PlaneVariation Fuchsian
open private exists_algebraic_center from ZilberPink.Recenter.Transfer
noncomputable section

variable {d r m : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z x : (obj p hp).X}
  (D : V.MonodromySplit (obj p hp).smooth z)

/-- Over an algebraic principal open, these two cases require no
assumption about the comparison or the connection on the arc. -/
theorem moving_atlas_of_small_ideals (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : V.monodromyDimension z ≤ 5 ∨ SpinSquare.Dimension.TernaryIdeals (A := obj p hp) D) :
    Nonempty (ArithmeticLieAtlas (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) := by
  obtain ⟨a, hx⟩ := exists_algebraic_center hp
  obtain ⟨N, _, hu⟩ := uniform_order ((r+r)*(r+r)) p.totalDegree
  let W := V.based (obj p hp).smooth z
  let P := punctures a N
  let o := AffineLine.of 0 (zero_notMem_punctures a N)
  let f := regular_arcMap a N
  have he : arcMap a N o = a := arcMap_zero a N _
  have hP := algebraic_punctures a N hx ha
  have hr : r*r ≤ (r+r)*(r+r) := Nat.mul_le_mul (by omega) (by omega)
  have hg := genericGroup_arc W a (hu _ hr W.endomorphisms.label _ le_rfl)
  have hf := genericGroup_arc (W.frozenPair a) a (hu _ le_rfl (W.frozenPair a).endomorphisms.label _ le_rfl)
  have hm := W.monodromy_eq_of_frozenPair (A := LineProduct.base P) (B := obj p hp) f o
  rw [he] at hm
  have hh := hm hf
  let T := pullSplit (A := LineProduct.base P) (B := obj p hp) f D o
    (by rw [he]; exact hg) (by rw [he]; exact hh)
  have hc : ArithmeticConnection (W.pullback f) := by
    rcases h with hs | hi
    · have hs' : (W.pullback f).monodromyDimension o ≤ 5 :=
        T.rank_eq.symm.trans_le (D.rank_eq.trans_le hs)
      let y : PathCover.punctured P := ⟨0, zero_notMem_punctures a N⟩
      exact (ScottMotion.arithmetic_iff_omissions hP (x := y) isAlgebraic_zero).mpr
        (SpinSquare.omits_of_dimension_le_five _ y hs')
    exact SpinSquare.Permuted.arithmetic_ternary T hi hP
  have hA : ArithmeticConnection (D.moving.variation.pullback f) :=
    (pullSplit_connection (B := obj p hp) f D o _ _).mp (hc.moving hP T)
  have hs : D.s ≤ r*r := (obj p hp).moving_rank_le V.asWeighted D
  obtain ⟨C, F, hF, hj, hJ⟩ := moving_arc_of_retained D a hg hh
    (hu _ (hs.trans hr) D.moving.variation.label _ le_rfl) hP hA
  exact (moving_comparison_iff_atlas D).mp (comparesWith_of_jets hF hx hj D.flat_bracket hJ)

end
end ZilberPink.Coordinates.FlagJets.Recenter
