import ZilberPink.BKUJointRestriction
import ZilberPink.BoundaryCount.Functions
import ZilberPink.BoundaryCount.LogLift
import ZilberPink.PointBounds.PeriodCoordinates
import ZilberPink.PointBounds.PeriodFrames

/-!
# Independence on a nonconstant disk germ

A single analytic function on a smooth curve either vanishes on
a neighborhood or has an isolated zero. A nonconstant germ
entering the neighborhood detects the first possibility. This
argument also works at a ramification point.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter FlagGerm
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {A : ModelObj} {r m : ℕ} (V : Variation A.M r)

private theorem zero_or_isolated {f : Vec 1 → ℂ} (hf : AnalyticAt ℂ f 0) :
    (∀ᶠ t in 𝓝 (0 : Vec 1), f t = 0) ∨ (∀ᶠ t in 𝓝 (0 : Vec 1), f t = 0 → t = 0) := by
  let q : ℂ → Vec 1 := fun z _ => z
  have hq : AnalyticAt ℂ q 0 := AnalyticAt.pi fun _ => analyticAt_id
  have h₀ : q 0 = 0 := rfl
  have he (t : Vec 1) : q (t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  have ht : Tendsto (fun t : Vec 1 => t 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto _
  rcases (hf.comp_of_eq hq h₀).eventually_eq_zero_or_eventually_ne_zero with h|h
  · left
    simpa only [Function.comp_apply,he] using ht.eventually h
  right
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h)] with t ht hz
  have h' : t 0 = 0 := by
    by_contra hn
    exact ht hn (by simpa only [Function.comp_apply,he] using hz)
  rw [←he t,h',h₀]

/-- The matrix F is any continuous normalized frame of the flag
along the disk. It need not be the Hodge splitting. -/
theorem independent_flag_germ (hA : A.M.SmoothOfDim 1) {c : ℂ} {g : ℂ → A.X}
    (hg : ContinuousAt (A.M.point ∘ g) c) (hn : ∃ᶠ t in 𝓝 c, g t ≠ g c)
    {F : ℂ → Mat r} (hF : ContinuousAt F c) (hc : F c = V.H (g c) (g c))
    (hf : ∀ᶠ t in 𝓝 c, ∀ i, step V.label (F t) i = step V.label (V.H (g c) (g t)) i)
    (hm : (m:ℤ) ≤ V.monodromyOrbitRank (g c)) :
    ∃ L : Mat r →ₗ[ℂ] Vec m, ∀ p : MvPolynomial (Fin m) ℂ,
      (∀ᶠ t in 𝓝 c, MvPolynomial.eval (L (difference V.weight V.label (F c) (F t))) p = 0) → p = 0 := by
  let x := g c
  let B := V.H x x
  have hB := (V.polarized x x (V.covers x)).basis
  obtain ⟨P⟩ := hA.exists_local_plot x
  obtain ⟨R,L,_,_,hR,hf',hi⟩ := V.exists_independent_moving_plot A.smooth P hm
  let f := fun t => L (grade V.weight V.label (B * (R t)⁻¹) - grade V.weight V.label B)
  refine ⟨L,fun p hp => hi p ?_⟩
  have ha : AnalyticAt ℂ (fun t => MvPolynomial.eval (f t) p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hf') _
  rcases zero_or_isolated ha with h|h
  · exact h
  let Q := fun y => ∃ T : Mat r, T.det ≠ 0 ∧
    (∀ i j, V.label j ≤ V.label i → T i j = (1 : Mat r) i j) ∧
    (∀ i, step V.label (V.H x y) i = step V.label (B*T⁻¹) i) ∧
    (MvPolynomial.eval (L (grade V.weight V.label (B*T⁻¹) - grade V.weight V.label B)) p = 0 → y = x)
  have hQ : A.M.Near x Q := by
    apply P.near_of_eventually
    filter_upwards [hR,h] with t ht hi'
    exact ⟨R t,ht.1,ht.2.1,ht.2.2.2,fun hh => by rw [hi' hh,P.center]⟩
  have hy : ∀ᶠ t in 𝓝 c, Q (g t) := by
    have h := (A.M.eventually_point_iff x (fun y => Q (A.M.value y))).mpr hQ
    simpa only [Function.comp_apply,ProjectiveModel.value_point] using hg.eventually h
  have he : Tendsto F (𝓝 c) (𝓝 B) := by simpa only [hc] using hF.tendsto
  rw [hc] at hp
  exfalso
  apply hn
  filter_upwards [hp,hf,hy,he.eventually (eventually_difference V.weight V.label hB)] with t hp hf hy h
  obtain ⟨T,ht,hl,hk,hv⟩ := hy
  rw [h T ht hl (fun i => (hf i).trans (hk i))] at hp
  exact not_not.mpr (hv hp)

end
end ZilberPink.Coordinates.Variation

/-!
# Continuing a lowering gauge to the sector

All entries of the lowering chart are rational expressions
defined at the center. The equations for the chart itself and
the nondegeneracy of the required matrices persist at infinity.
-/

namespace ZilberPink.Coordinates.SectorPlot

open Matrix Filter FlagGerm
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r m : ℕ} {b C : ℝ} {c : ℂ} {F G : ℂ → Mat r}

def RegularFrame (b : ℝ) (c : ℂ) (F : ℂ → Mat r) :=
  ∀ i j, Regular b c (fun t => F t i j)

namespace RegularFrame

theorem const (A : Mat r) : RegularFrame b c (fun _ => A) := fun _ _ => Regular.const _

theorem mul (hF : RegularFrame b c F) (hG : RegularFrame b c G) :
    RegularFrame b c (fun t => F t*G t) :=
  fun i j => Regular.sum _ fun k => (hF i k).mul (hG k j)

theorem det (hF : RegularFrame b c F) : Regular b c (fun t => (F t).det) := by
  simp_rw [Matrix.det_apply']
  exact Regular.sum _ fun σ => (Regular.const _).mul (Regular.prod _ fun i => hF (σ i) i)

theorem adjugate (hF : RegularFrame b c F) : RegularFrame b c (fun t => (F t).adjugate) := by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply det
  intro k l
  simp_rw [Matrix.updateRow_apply]
  split
  · exact Regular.const _
  · exact hF _ _

theorem inv (hF : RegularFrame b c F) (hd : (F c).det ≠ 0) :
    RegularFrame b c (fun t => (F t)⁻¹) := by
  intro i j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (hF.det.inv hd).mul (hF.adjugate i j)

theorem linear (hF : RegularFrame b c F) (L : Mat r →ₗ[ℂ] Vec m) (i : Fin m) :
    Regular b c (fun t => L (F t) i) := by
  let u : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v j k => v (j,k), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let A := LinearMap.toMatrix' (L.comp u)
  have he (t) : L (F t) i = A.mulVec (fun ij => F t ij.1 ij.2) i := by
    rw [show A = LinearMap.toMatrix' (L.comp u) from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  simp only [he]
  exact Regular.sum _ fun ij => (Regular.const (A i ij)).mul (hF ij.1 ij.2)

theorem slice (a : Fin r → ℤ) (hF : RegularFrame b c F) (hd : (F c).det ≠ 0) :
    RegularFrame b c (fun t => LowerGauge.sliceCoordinates a (F c) (F t)) := by
  let X := fun t => (F c)⁻¹ * F t
  have hX : RegularFrame b c X := (const _).mul hF
  have hx : X c = 1 := (F c).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd)
  have he : RegularFrame b c (fun t => LowerGauge.eliminate a (X t)) := by
    intro i j
    let A : ℂ → Mat r := fun t k l => if a i < a l then X t k l else (1:Mat r) k l
    have hA : RegularFrame b c A := by
      intro k l
      by_cases h : a i < a l
      · simpa only [A,if_pos h] using hX k l
      · simpa only [A,if_neg h] using Regular.const (b:=b) (c:=c) ((1:Mat r) k l)
    have h₀ : A c = 1 := by ext; simp [A,hx]
    exact hA.inv (by rw [h₀,Matrix.det_one]; exact one_ne_zero) i j
  exact he.inv (by simp [hx])

theorem difference (w : ℤ) (a : Fin r → ℤ) (hF : RegularFrame b c F) (hd : (F c).det ≠ 0) :
    RegularFrame b c (fun t => FlagGerm.difference w a (F c) (F t)) := by
  let X := fun t => F c * LowerGauge.sliceCoordinates a (F c) (F t)
  have hX : RegularFrame b c X := (const _).mul (slice a hF hd)
  have hx : (X c).det ≠ 0 := by simpa [X,LowerGauge.sliceCoordinates_self a hd] using hd
  have hg : RegularFrame b c (fun t => grade w a (X t)) := (hX.mul (const _)).mul (hX.inv hx)
  intro i j
  change Regular b c (fun t => grade w a (X t) i j - grade w a (F c) i j)
  simpa only [sub_eq_add_neg] using (hg i j).add (Regular.const (-(grade w a (F c) i j)))

end RegularFrame

theorem sector_slice (a : Fin r → ℤ) (hc : c ∈ half b) (hf : ContinuousAt F c)
    (hF : RegularFrame b c F) (hd : (F c).det ≠ 0) (C : ℝ) :
    ∀ᶠ t in tail C, let R := LowerGauge.sliceCoordinates a (F c) (F t)
      R.det ≠ 0 ∧ (∀ i j, a j ≤ a i → R i j = (1:Mat r) i j) ∧
      ∀ i, step a (F c * R) i = step a (F t) i := by
  let R := fun t => LowerGauge.sliceCoordinates a (F c) (F t)
  let G := fun t => F c * R t
  have hR : RegularFrame b c R := hF.slice a hd
  have hG : RegularFrame b c G := (RegularFrame.const _).mul hR
  have hs := hf.tendsto.eventually (LowerGauge.eventually_sliceCoordinates a hd)
  have hr : (R c).det ≠ 0 := hs.self_of_nhds.1
  have hg (t) (ht : (R t).det ≠ 0) : (G t).det ≠ 0 := by
    rw [show G t = F c * R t from rfl,Matrix.det_mul]
    exact mul_ne_zero hd ht
  have hl (i j) : ∀ᶠ t in tail C, a j ≤ a i → R t i j = (1:Mat r) i j := by
    by_cases h : a j ≤ a i
    · have he : Regular b c (fun t => R t i j - (1:Mat r) i j) := by
        simpa only [sub_eq_add_neg] using (hR i j).add (Regular.const (-(1:Mat r) i j))
      have hv := he.zero_of_near hc (hs.mono fun _ ht => sub_eq_zero.mpr (ht.2.1 i j h)) C
      exact hv.mono fun _ ht _ => sub_eq_zero.mp ht
    exact Eventually.of_forall fun _ ht => (h ht).elim
  have he (ij : Fin r × Fin r) : ∀ᶠ t in tail C, flagMatch a (G t) (F t) ij = 0 := by
    have hm : Regular b c (fun t => flagMatch a (G t) (F t) ij) := by
      unfold flagMatch
      split
      · exact hG.adjugate.mul hF _ _
      · exact Regular.const _
    apply hm.zero_of_near hc _ C
    filter_upwards [hs,(continuous_id.matrix_det.continuousAt.comp hf).eventually_ne hd] with t ht hn
    exact congrFun ((flagMatch_eq_zero a (hg t ht.1) hn).mpr ht.2.2) ij
  filter_upwards [hR.det.nonzero hc hr C,hF.det.nonzero hc hd C,eventually_all.mpr he,
    eventually_all.mpr (fun i => eventually_all.mpr (hl i))] with t ht hn he hl
  exact ⟨ht,hl,(flagMatch_eq_zero a (hg t ht) hn).mp (funext he)⟩

end
end ZilberPink.Coordinates.SectorPlot

/-!
# Independence in a prescribed marking

The center of the lowering chart is transported from a genuine
fiber. A fixed right factor aligns the holomorphic chart with
that splitting without changing its flags.
-/

namespace ZilberPink.Coordinates.Variation

open SectorPlot Filter Set Energy.Hermitian EndCover FlagGerm HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {M : ModelObj} {d m : ℕ} (V : Variation M.M d) {y : M.X}
    {g : ℂ → M.X} {A : ℂ → RationalChange d} {F : ℂ → Mat d} {c : ℂ}

private theorem change_difference (w : ℤ) (a : Fin d → ℤ) (T : RationalChange d) (X Y : Mat d) :
    difference w a (T.l*X) (T.l*Y) = T.l * difference w a X Y * T.v := by
  have hi : T.l⁻¹ = T.v := Matrix.inv_eq_left_inv T.vl
  have hs : LowerGauge.sliceCoordinates a (T.l*X) (T.l*Y) = LowerGauge.sliceCoordinates a X Y := by
    have he : T.v * (T.l * Y) = Y := by rw [←mul_assoc,T.vl,one_mul]
    simp only [LowerGauge.sliceCoordinates,Matrix.mul_inv_rev,hi,mul_assoc,he]
  rw [difference,difference,hs,mul_sub,sub_mul]
  simp only [grade,Matrix.mul_inv_rev,hi,mul_assoc]

theorem independent_marked_germ (hM : M.M.SmoothOfDim 1) (hg : M.M.HolomorphicCurveAt g c)
    (hn : ∃ᶠ t in 𝓝 c, g t ≠ g c) (ha : V.FlatAt y g A c) (hf : ContinuousAt F c)
    (hd : (F c).det ≠ 0)
    (hs : ∀ᶠ t in 𝓝 c, ∀ i, step V.label (F t) i = step V.label (V.flatFrame g A t) i)
    (hm : (m:ℤ) ≤ V.monodromyOrbitRank y) :
    ∃ (γ : Path (M.M.point (g c)) (M.M.point y)) (K : Mat d) (L : Mat d →ₗ[ℂ] Vec m),
      F c*K = (V.transportedFrame γ).val ∧
      (∀ i, step V.label K i = step V.label 1 i) ∧
      ∀ p : MvPolynomial (Fin m) ℂ,
        (∀ᶠ t in 𝓝 c, MvPolynomial.eval (L (difference V.weight V.label (F c*K) (F t*K))) p = 0) →
          p = 0 := by
  obtain ⟨γ,hγ⟩ := ha.1
  let B := (V.transportedFrame γ).val
  have hb : B = V.flatFrame g A c := by
    change (V.transportChange γ).l * _ = _
    rw [hγ]
    rfl
  let K := (F c)⁻¹ * B
  have hu := isUnit_iff_ne_zero.mpr hd
  have he : F c*K = B := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have hk (i) : step V.label K i = step V.label 1 i := by
    have h := step_mul_congr (F c)⁻¹ (hs.self_of_nhds i).symm
    rwa [←hb,Matrix.nonsing_inv_mul _ hu] at h
  let T := V.transportChange γ.symm
  let P := fun t => T * A t
  have hp : P c = 1 := by simp [P,T,transportChange_symm,hγ]
  let G := fun t => T.l * (F t*K)
  have hc : G c = V.H (g c) (g c) := by
    rw [show G c = T.l * (F c*K) from rfl,he,hb,flatFrame,←mul_assoc,←RationalChange.mul_l,show T * A c = 1 from hp,
      RationalChange.one_l,one_mul]
  have hG : ContinuousAt G c := continuousAt_const.mul (hf.mul continuousAt_const)
  have hfg : ∀ᶠ t in 𝓝 c, ∀ i, step V.label (G t) i = step V.label (V.H (g c) (g t)) i := by
    filter_upwards [hs,(ha.transport γ.symm).steps hp] with t hs ht i
    have h := step_mul_congr (F t) (hk i)
    rw [mul_one] at h
    have hh := step_mul_congr T.l (h.trans (hs i))
    have eq : T.l * V.flatFrame g A t = V.flatFrame g P t := by
      simp only [flatFrame,P,RationalChange.mul_l,mul_assoc]
    rw [eq] at hh
    exact hh.trans (ht i)
  obtain ⟨L,hL⟩ := V.independent_flag_germ hM hg.continuousAt hn hG hc hfg
    (hm.trans_eq (V.monodromyOrbitRank_constant y (g c)))
  refine ⟨γ,K,L.comp ((LinearMap.mulRight ℂ T.v).comp (LinearMap.mulLeft ℂ T.l)),he,hk,
    fun p h => hL p ?_⟩
  filter_upwards [h] with t ht
  rw [show G c = T.l * (F c*K) from rfl,show G t = T.l * (F t*K) from rfl,change_difference]
  exact ht

end
end ZilberPink.Coordinates.Variation

/-!
# Independent period coordinates in the peripheral marking

The logarithmic lift, metric estimates, flags and period
coordinates all use the same ramification and marking.
-/

namespace ZilberPink.Coordinates.Variation

open SectorPlot Filter Set Energy.Hermitian EndCover FlagGerm HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {M : ModelObj} {d m : ℕ} {V : Variation M.M d} {y : M.X}
    {p : ℂ} {r R : ℝ} {f : ℂ → M.X} {T : RationalChange d} {D : V.LogDisk p r f y T}
    {H : ℂ → Mat d} {A : ℂ → RationalChange d}

def LogDisk.sectorFrame (D : V.LogDisk p r f y T) (t : ℂ) :=
  D.frame (parameter t) (-(turn⁻¹*t))

theorem LogDisk.Lift.sectorFrame (h : D.Lift H) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ i j, Expression b (fun t => D.sectorFrame t i j)) ∧
      ∀ t ∈ half b, (D.sectorFrame t).det ≠ 0 ∧
        ∀ i, step V.label (D.sectorFrame t) i = step V.label (H (-(turn⁻¹*t))) i := by
  let X := fun t u => phase D.N ((-turn⁻¹)*u) * D.A t
  have hn : IsNilpotent ((-turn⁻¹) • D.N) := by
    obtain ⟨j,hj⟩ := D.nilp
    exact ⟨j,by rw [smul_pow,hj,smul_zero]⟩
  have hp : LogPolynomial.Frame (fun _ u => phase D.N ((-turn⁻¹)*u)) := by
    have hh (t : ℂ) : phase D.N ((-turn⁻¹)*t) = NormedSpace.exp (t • ((-turn⁻¹) • D.N)) := by
      rw [phase,smul_smul,mul_comm]
    simp only [hh]
    exact LogPolynomial.Frame.exp_nilpotent hn
  have hD : LogPolynomial.Frame X := hp.mul (LogPolynomial.Frame.analytic
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp D.analytic i) j))
  let F := fun t => X (parameter t) t
  have he : F = D.sectorFrame := by funext t; simp only [F,X,LogDisk.sectorFrame,LogDisk.frame,neg_mul]
  rw [←he]
  obtain ⟨b,hb⟩ := expressions (fun ij : Fin d × Fin d => hD ij.1 ij.2)
  obtain ⟨l,hl⟩ := eventually_parameter (h.branches.and D.marked)
  refine ⟨max 0 (max b l),le_max_left _ _,fun i j => ?_,fun t ht => ?_⟩
  · exact ⟨fun t ht => (hb (i,j)).analytic t ((le_max_left b l).trans_lt ((le_max_right _ _).trans_lt ht)),
      (hb (i,j)).form⟩
  obtain ⟨hh,hd,_⟩ := hl t ((le_max_right b l).trans_lt ((le_max_right _ _).trans_lt ht))
  rw [he]
  refine ⟨by rw [LogDisk.sectorFrame,LogDisk.frame,Matrix.det_mul];exact mul_ne_zero (phase_det _ _) hd,
    hh _ ?_⟩
  rw [parameter,mul_neg,mul_inv_cancel_left₀ turn_ne]

variable (V)

theorem coherent_independent_sector (hM : M.M.SmoothOfDim 1)
    (hf : ∀ t ∈ finiteEnd p R, M.M.HolomorphicCurveAt f t)
    (hn : ∀ t ∈ finiteEnd p R, ∃ᶠ u in 𝓝 t, f u ≠ f t)
    (hr : 0 < r) (hr' : r < R) (hm : (m:ℤ) ≤ V.monodromyOrbitRank y)
    (h : D.Lift H)
    (hA : ∀ t ∈ half 0, V.FlatAt y (f ∘ disk p r D.m) A t ∧
      V.flatFrame (f ∘ disk p r D.m) A t = H (-(turn⁻¹*t))) :
    ∃ (x : M.X) (γ₀ : Path (M.M.point x) (M.M.point y)) (L : Mat d →ₗ[ℂ] Vec m)
      (s : ℕ) (B : SectorPlot.Data m s) (a k : ℕ),
      let g := f ∘ disk p r D.m
      let W := V.endomorphisms.endomorphisms
      let X := (V.transportedFrame γ₀).val
      (∀ i j, AnalyticAt ℂ (B i j) 0) ∧ ∀ C : ℝ,
        (∀ P : MvPolynomial (Fin m) ℂ, (∃ᶠ t in tail C, MvPolynomial.eval (value B t) P = 0) → P = 0) ∧
        ∀ᶠ t in tail C, row B 0 t ≠ 0 ∧ ∃ (γ : Path (M.M.point (g t)) (M.M.point y)) (U : Mat d),
          (V.transportedFrame γ).val = H (-(turn⁻¹*t)) ∧
          (∀ i, (weilForm W.weight W.label (W.Q y) (W.transportedFrame γ).val i i).re ≤ (a:ℝ)*(1+‖t‖)^k) ∧
          U.det ≠ 0 ∧ (∀ i j, V.label j ≤ V.label i → U i j = (1:Mat d) i j) ∧
          (∀ i, step V.label (V.transportedFrame γ).val i = step V.label (X*U⁻¹) i) ∧
          value B t = L (grade V.weight V.label (X*U⁻¹) - grade V.weight V.label X) := by
  obtain ⟨b,hb,hF,he⟩ := h.sectorFrame
  let g := f ∘ disk p r D.m
  let c : ℂ := ↑(b+1)
  have hc : c ∈ half b := lt_add_one b
  have hc' : c ∈ half 0 := hb.trans_lt hc
  have hh (t) (ht : t ∈ half 0) : M.M.HolomorphicCurveAt g t :=
    (hf _ (disk_mem hr hr' t ht)).comp (analytic_disk p r D.m t)
  obtain ⟨a,k,hk⟩ := V.flat_diagonal hh (fun t ht => (hA t ht).1)
  have hn' : ∃ᶠ t in 𝓝 c, g t ≠ g c := by
    have h := hn _ (disk_mem (n:=D.m) hr hr' c hc')
    rw [←disk_open hr D.pos c] at h
    exact h
  have hflatstep (t) (ht : t ∈ half b) (i) : step V.label (D.sectorFrame t) i = step V.label (V.flatFrame g A t) i := by
    rw [(he t ht).2 i,(hA t (hb.trans_lt ht)).2]
  have hf' : ContinuousAt D.sectorFrame c := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((hF i j).analytic c hc).continuousAt
  obtain ⟨γ₀,K,L,hg,hstep,hL⟩ := V.independent_marked_germ hM (hh c hc') hn' (hA c hc').1 hf'
    (he c hc).1 (((open_half b).eventually_mem hc).mono hflatstep) hm
  let G := fun t => D.sectorFrame t * K
  change G c = _ at hg
  have hg' : ContinuousAt G c := hf'.mul continuousAt_const
  have hF' : RegularFrame b c D.sectorFrame := fun i j => Regular.expression (hF i j)
  have hG : RegularFrame b c G := hF'.mul (RegularFrame.const _)
  have hflag (t) (ht : t ∈ half b) (i) : step V.label (G t) i = step V.label (V.flatFrame g A t) i := by
    have h := step_mul_congr (D.sectorFrame t) (hstep i)
    rw [mul_one] at h
    exact h.trans (hflatstep t ht i)
  let v := fun t => L (difference V.weight V.label (G c) (G t))
  have hd : (G c).det ≠ 0 := hg.symm ▸ (V.transportedFrame γ₀).property
  have hv (i) : Regular b c (fun t => v t i) := (hG.difference V.weight V.label hd).linear L i
  obtain ⟨s,B,hB,hB'⟩ := rows hc hv
  refine ⟨g c,γ₀,L,s,B,a,k,hB,fun C => ⟨fun Q hQ => ?_,?_⟩⟩
  · apply hL Q
    have he' : ∃ᶠ t in tail C, MvPolynomial.eval (v t) Q = 0 :=
      (hQ.and_eventually (hB' C)).mono fun t ht => by rw [←ht.2.2,ht.1]
    exact (Regular.polynomial Q hv).zero_of_tail hc he'
  filter_upwards [hB' C,sector_slice V.label hc hg' hG hd C,eventually_half b C,
    eventually_half 1 C] with t hv' hs ht ht'
  obtain ⟨γ,hγ,hγ'⟩ := hk t ht'.le
  let U := LowerGauge.sliceCoordinates V.label (G c) (G t)
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr hs.1
  refine ⟨hv'.1,γ,U⁻¹,hγ.trans (hA t (hb.trans_lt ht)).2,hγ',(U.isUnit_nonsing_inv_det hu).ne_zero,
    LowerGauge.inv_lower hs.1 hs.2.1,fun i => ?_,?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv _ hu,hγ,←hg]
    exact (hflag t ht i).symm.trans (hs.2.2 i).symm
  rw [Matrix.nonsing_inv_nonsing_inv _ hu,hv'.2,←hg]
  rfl

end
end ZilberPink.Coordinates.Variation
