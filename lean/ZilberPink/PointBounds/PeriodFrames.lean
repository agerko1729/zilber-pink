import ZilberPink.ARRegularHom
import ZilberPink.FlagSlice
import ZilberPink.LowerEquations
import ZilberPink.LowerGrade
import ZilberPink.MOMatrixGroup
import ZilberPink.PathContinuation
import ZilberPink.VariationGauge

/-!
# Continuing polynomial relations on a period flag

The equations are tested on every invertible frame of the given
filtration. This makes them independent of the holomorphic lift.
They persist under continuation around every based loop.
-/

namespace ZilberPink.Coordinates

open Filter Set unitInterval
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace FlagGerm

variable {r : ℕ}

abbrev Poly (r : ℕ) := MvPolynomial (Fin r × Fin r) ℂ

def eval (p : Poly r) (B : Mat r) : ℂ := MvPolynomial.eval (fun ij => B ij.1 ij.2) p

theorem analytic_eval (p : Poly r) (B : Mat r) : AnalyticAt ℂ (eval p) B := by
  have h : AnalyticAt ℂ (fun (T : Mat r) i j => T i j) B := analyticAt_id
  exact AnalyticAt.aeval_mvPolynomial (f := fun (T : Mat r) (ij : Fin r × Fin r) => T ij.1 ij.2)
    (fun ij => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h ij.1) ij.2) p

def Vanishes (a : Fin r → ℤ) (p : Poly r) (B : Mat r) : Prop :=
  ∀ D : Mat r, D.det ≠ 0 → (∀ k, step a D k = step a B k) → eval p D = 0

theorem vanishes_congr {a : Fin r → ℤ} {p : Poly r} {B C : Mat r}
    (he : ∀ k, step a B k = step a C k) : Vanishes a p B ↔ Vanishes a p C := by
  simp only [Vanishes, he]

theorem vanishes_iff (a : Fin r → ℤ) (p : Poly r) {B : Mat r} (hb : B.det ≠ 0) :
    Vanishes a p B ↔ ∀ K : Mat r, K.det ≠ 0 → (∀ k, step a K k = step a 1 k) →
      eval p (B*K) = 0 := by
  constructor
  · intro h K hd he
    refine h _ (by rw [Matrix.det_mul]; exact mul_ne_zero hb hd) fun k => ?_
    simpa only [mul_one] using step_mul_congr B (he k)
  intro h D hd he
  have hu := isUnit_iff_ne_zero.mpr hb
  have hK : (B⁻¹*D).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (B.isUnit_nonsing_inv_det hu).ne_zero hd
  have hh := h _ hK (fun k => by
    simpa only [B.nonsing_inv_mul hu] using step_mul_congr B⁻¹ (he k))
  rwa [Matrix.mul_nonsing_inv_cancel_left _ _ hu] at hh

end FlagGerm

namespace Variation

open FlagGerm
variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x i j : X} (p : Poly r)

def FrameGerm (i : X) (T : Mat r) (x : X) : Prop :=
  M.Near x (fun y => Vanishes V.label p (T * V.H i y))

private theorem near_frameGerm (A : M.LocalPlot univ x d) (hi : x ∈ V.patch i)
    {T : Mat r} (hd : T.det ≠ 0) :
    M.Near x (fun y => V.FrameGerm p i T y ↔ V.FrameGerm p i T x) := by
  by_cases h : V.FrameGerm p i T x
  · exact (ProjectiveModel.Near.near h).mono fun _ hy => iff_of_true hy h
  have ht := A.plot.eventually_of_near (A.center.symm ▸ V.openPatch i x hi)
  obtain ⟨B,hB⟩ := V.transversality i d A.g A.plot ht
  have ha : AnalyticAt ℂ B 0 := AnalyticAt.pi fun k => AnalyticAt.pi (hB.analytic k)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hB.flags)
  let U := Metric.ball (0 : Vec d) ε
  apply A.near_of_eventually
  filter_upwards [Metric.ball_mem_nhds _ he, A.plot.eventually_plot] with t hu hg
  refine ⟨fun h' => ?_, fun hh => (h hh).elim⟩
  have hz : ∀ᶠ s in 𝓝 t, Vanishes V.label p (T * V.H i (A.g s)) := by
    let F := fun y => Vanishes V.label p (T * V.H i y)
    have hv := hg.eventually_of_near (P := F) (by simpa only [add_zero] using h')
    have hsub : Tendsto (fun s : Vec d => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec d => s-t)).tendsto t
    simpa only [add_sub_cancel] using hsub.eventually hv
  have hdet (s) (hs : s ∈ U) : (T*B s).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hd (hε hs).2.1
  have heq (s) (hs : s ∈ U) : Vanishes V.label p (T * V.H i (A.g s)) ↔ Vanishes V.label p (T*B s) :=
    vanishes_congr fun k => (step_mul_congr T ((hε hs).2.2 k)).symm
  apply A.near_of_eventually
  filter_upwards [Metric.ball_mem_nhds _ he] with s hs
  apply (heq s hs).mpr
  apply (vanishes_iff _ _ (hdet s hs)).mpr
  intro K hK hflag
  let f := fun z => eval p (T * B z * K)
  have hf : AnalyticOnNhd ℂ f U := fun z hzu => (analytic_eval p _).comp
    (((LinearMap.toContinuousLinearMap (sandwich T K)).analyticAt _).comp (hε hzu).1)
  have hzero : f =ᶠ[𝓝 t] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu,hz] with v hv hz
    exact (vanishes_iff _ _ (hdet v hv)).mp ((heq v hv).mp hz) K hK hflag
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hu hzero hs

private theorem frameGerm_transition (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (T : Mat r) :
    V.FrameGerm p j (T * (V.transition hi hj).l) x ↔ V.FrameGerm p i T x := by
  have hl := ((V.openPatch i x hi).and (V.openPatch j x hj)).and (V.locallyConstant i j x hi hj)
  have hm := hl.mono (Q := fun y => Vanishes V.label p (T * (V.transition hi hj).l * V.H j y) ↔
      Vanishes V.label p (T * V.H i y)) (by
    rintro y ⟨⟨hyi,hyj⟩,he⟩
    have he' : V.transition hyi hyj = V.transition hi hj :=
      RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) he)
    rw [←he',mul_assoc]
    exact vanishes_congr fun k => step_mul_congr T
      ((columnSpace_mul _ _ _).trans (V.transition_step hyi hyj k)))
  exact ⟨fun h => (hm.and h).mono fun _ hh => hh.1.mp hh.2,
    fun h => (hm.and h).mono fun _ hh => hh.1.mpr hh.2⟩

theorem frameGerm_loop [IrreducibleSpace X] (hs : M.Smooth) (γ : Path (M.point x) (M.point x)) :
    V.FrameGerm p x 1 x → V.FrameGerm p x (V.transportChange γ).v x := by
  let a := fun t : I => M.value (γ t)
  let T := fun t => (V.transportAlong γ t).v
  let F := fun t => V.FrameGerm p (a t) (T t) (a t)
  have hf : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).mpr fun t => ?_
    obtain ⟨A⟩ := hs.2.exists_local_plot (a t)
    have hn := V.near_frameGerm p A (V.covers (a t)) ((V.transportAlong γ t).reverse.det_left_ne_zero)
    have hh : ∀ᶠ z in 𝓝 (γ t), V.FrameGerm p (a t) (T t) (M.value z) ↔ F t :=
      (M.eventually_point_iff (a t) _).mpr hn
    filter_upwards [V.transportAlong_near γ t,(γ.continuous.tendsto t).eventually hh] with u hu hy
    obtain ⟨hp,he⟩ := hu
    have he' : T t * (V.transition hp (V.covers (a u))).l = T u := by
      unfold T
      rw [← he]
      change (_ * _) * _ = _
      rw [mul_assoc,RationalChange.vl,mul_one]
    have hz := V.frameGerm_transition p hp (V.covers (a u)) (T t)
    rw [he'] at hz
    exact propext (hz.trans hy)
  have hz : T 0 = 1 := by simp [T,RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have hu : T 1 = (V.transportChange γ).v := by simp [T]
  have he := hf.apply_eq_of_preconnectedSpace 0 1
  simp only [F,a,Path.source,Path.target,ProjectiveModel.value_point,hz,hu] at he
  exact he.mp

end Variation
end
end ZilberPink.Coordinates

/-!
# Rational coordinates of a filtration near a reference frame

Gaussian elimination and the grading difference have rational
entries with denominators nonzero at the reference frame.
-/

namespace ZilberPink.Coordinates.FlagGerm

open Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {B : Mat r}

def Fraction (B : Mat r) (f : Mat r → ℂ) : Prop :=
  ∃ p q : Poly r, eval q B ≠ 0 ∧ ∀ᶠ D in 𝓝 B, f D * eval q D = eval p D

namespace Fraction

variable {f g : Mat r → ℂ}

theorem const (c : ℂ) : Fraction B (fun _ => c) :=
  ⟨MvPolynomial.C c,1,by simp [eval],Eventually.of_forall fun _ => by simp [eval]⟩

theorem entry (i j : Fin r) : Fraction B (fun D => D i j) :=
  ⟨MvPolynomial.X (i,j),1,by simp [eval],Eventually.of_forall fun _ => by simp [eval]⟩

theorem add (hf : Fraction B f) (hg : Fraction B g) : Fraction B (fun D => f D + g D) := by
  obtain ⟨p,q,hn,hp⟩ := hf
  obtain ⟨s,t,hm,hs⟩ := hg
  refine ⟨p*t+s*q,q*t,by simpa only [eval,map_mul] using mul_ne_zero hn hm,?_⟩
  filter_upwards [hp,hs] with D h h'
  simp only [eval,map_add,map_mul] at *
  rw [←h,←h']
  ring

theorem mul (hf : Fraction B f) (hg : Fraction B g) : Fraction B (fun D => f D * g D) := by
  obtain ⟨p,q,hn,hp⟩ := hf
  obtain ⟨s,t,hm,hs⟩ := hg
  refine ⟨p*s,q*t,by simpa only [eval,map_mul] using mul_ne_zero hn hm,?_⟩
  filter_upwards [hp,hs] with D h h'
  simp only [eval,map_mul] at *
  rw [←h,←h']
  ring

theorem inv (hf : Fraction B f) (h : f B ≠ 0) : Fraction B (fun D => (f D)⁻¹) := by
  obtain ⟨p,q,hn,hp⟩ := hf
  have hm : eval p B ≠ 0 := hp.self_of_nhds ▸ mul_ne_zero h hn
  refine ⟨q,p,hm,?_⟩
  filter_upwards [hp,(analytic_eval p B).continuousAt.eventually_ne hm] with D he hd
  have hD : f D ≠ 0 := by intro h'; rw [←he,h',zero_mul] at hd; exact hd rfl
  rw [←he,←mul_assoc,inv_mul_cancel₀ hD,one_mul]

theorem sum {I : Type} (S : Finset I) {f : I → Mat r → ℂ}
    (h : ∀ i ∈ S, Fraction B (f i)) : Fraction B (fun D => ∑ i ∈ S, f i D) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (B := B) 0
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem polynomial {I : Type} {F : Mat r → I → ℂ}
    (h : ∀ i, Fraction B (fun D => F D i)) (p : MvPolynomial I ℂ) :
    Fraction B (fun D => MvPolynomial.eval (F D) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using const (B := B) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (h i)

theorem continuousAt (hf : Fraction B f) : ContinuousAt f B := by
  obtain ⟨p,q,hn,hp⟩ := hf
  have hq := (analytic_eval q B).continuousAt
  apply ((analytic_eval p B).continuousAt.div hq hn).congr_of_eventuallyEq
  filter_upwards [hp,hq.eventually_ne hn] with D he hd
  exact (eq_div_iff hd).mpr he

theorem congr (hf : Fraction B f) (he : g =ᶠ[𝓝 B] f) : Fraction B g := by
  obtain ⟨p,q,hn,hp⟩ := hf
  exact ⟨p,q,hn,(he.and hp).mono fun _ h => by rw [h.1,h.2]⟩

end Fraction

def Entries (B : Mat r) (F : Mat r → Mat r) := ∀ i j, Fraction B (fun D => F D i j)

namespace Entries
variable {F H : Mat r → Mat r}

theorem const (D : Mat r) : Entries B (fun _ => D) := fun _ _ => Fraction.const _

theorem mul (hF : Entries B F) (hH : Entries B H) : Entries B (fun D => F D * H D) :=
  fun i j => Fraction.sum Finset.univ fun l _ => (hF i l).mul (hH l j)

theorem inv (hF : Entries B F) (hd : (F B).det ≠ 0) : Entries B (fun D => (F D)⁻¹) := by
  have he (p : Poly r) : Fraction B (fun D => eval p (F D)) :=
    Fraction.polynomial (fun ij : Fin r × Fin r => hF ij.1 ij.2) p
  have hc : ContinuousAt F B := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (hF i j).continuousAt
  intro i j
  obtain ⟨p,q,h⟩ := FrameRegular.inv_entry i j
  refine ((he p).mul ((he q).inv (h _ hd).1)).congr ?_
  filter_upwards [(continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hd] with A hA
  simpa only [eval,div_eq_mul_inv] using (h _ hA).2

theorem linear {k : ℕ} (hF : Entries B F) (L : Mat r →ₗ[ℂ] Vec k) (j : Fin k) :
    Fraction B (fun D => L (F D) j) := by
  let u : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v i l => v (i,l), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let T := LinearMap.toMatrix' (L.comp u)
  have he (D) : L (F D) j = T.mulVec (fun il => F D il.1 il.2) j := by
    rw [show T = LinearMap.toMatrix' (L.comp u) from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  simp only [he]
  exact Fraction.sum Finset.univ fun il _ => (Fraction.const (T j il)).mul (hF il.1 il.2)

theorem eliminate (a : Fin r → ℤ) (hF : Entries B F) (he : F B = 1) :
    Entries B (fun D => LowerGauge.eliminate a (F D)) := by
  intro i j
  let C : Mat r → Mat r := fun D l m => if a i < a m then F D l m else (1 : Mat r) l m
  have hc : Entries B C := by
    intro l m
    by_cases h : a i < a m
    · simpa only [C,if_pos h] using hF l m
    · simpa only [C,if_neg h] using Fraction.const (B := B) ((1 : Mat r) l m)
  have h₀ : C B = 1 := by ext l m; simp [C,he]
  exact hc.inv (by rw [h₀,Matrix.det_one]; exact one_ne_zero) i j

end Entries

def difference (w : ℤ) (a : Fin r → ℤ) (B D : Mat r) :=
  grade w a (B * LowerGauge.sliceCoordinates a B D) - grade w a B

theorem entries_difference (w : ℤ) (a : Fin r → ℤ) (hd : B.det ≠ 0) :
    Entries B (difference w a B) := by
  let E := fun D => LowerGauge.eliminate a (B⁻¹ * D)
  have h₀ : B⁻¹*B = 1 := B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd)
  have hI : Entries B id := fun i j => Fraction.entry i j
  have hE : Entries B E := Entries.eliminate a ((Entries.const B⁻¹).mul hI) h₀
  let H := fun D => B * LowerGauge.sliceCoordinates a B D
  have hh : Entries B H := (Entries.const B).mul (hE.inv (by simp [E,h₀]))
  have hu : (H B).det ≠ 0 := by simpa [H,LowerGauge.sliceCoordinates_self a hd] using hd
  have hg : Entries B (fun D => grade w a (H D)) :=
    (hh.mul (Entries.const _)).mul (hh.inv hu)
  intro i j
  change Fraction B (fun D => grade w a (H D) i j - grade w a B i j)
  simpa only [sub_eq_add_neg] using (hg i j).add (Fraction.const (-(grade w a B i j)))

end
end ZilberPink.Coordinates.FlagGerm

/-!
# From lowering coordinates to relations on the entire frame fiber

The frames of a fixed flag form an open subset of a linear space.
A polynomial identity holding near one frame therefore holds
at every frame of the flag. This is needed because Cramer's
rule only gives a rational expression locally.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace FlagGerm

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r}

theorem vanishes_of_near {p : Poly r} (hd : B.det ≠ 0)
    (hp : ∀ᶠ D in 𝓝 B, (∀ k, step a D k = step a B k) → eval p D = 0) :
    Vanishes a p B := by
  intro C hc he
  let F := fun t : ℂ => B + t • (C - B)
  have h₀ : F 0 = B := by simp [F]
  have h₁ : F 1 = C := by simp [F]
  have hf (t) : AnalyticAt ℂ F t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hm (t : ℂ) : flagMatch a B (F t) = 0 := by
    have hB := (flagMatch_eq_zero a hd hd).mpr fun _ => rfl
    have hC := (flagMatch_eq_zero a hd hc).mpr fun k => (he k).symm
    funext ij
    have h := congrFun hB ij
    have h' := congrFun hC ij
    by_cases hz : a ij.1 < a ij.2
    · simp only [flagMatch, if_pos hz, Pi.zero_apply] at h h'
      simp [flagMatch, hz, F, mul_add, mul_sub, h, h']
    · simp [flagMatch, hz]
  have ha : AnalyticOnNhd ℂ (eval p ∘ F) univ := fun t _ => (analytic_eval _ _).comp (hf t)
  have ht : Tendsto F (𝓝 0) (𝓝 B) := h₀ ▸ (hf 0).continuousAt.tendsto
  have hz : eval p ∘ F =ᶠ[𝓝 0] 0 := by
    filter_upwards [ht.eventually hp, ht.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hd)] with t he' hdet
    exact he' (fun k => ((flagMatch_eq_zero a hd hdet).mp (hm t) k).symm)
  simpa [h₁] using ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ 0) hz (mem_univ 1)

theorem eventually_difference (w : ℤ) (a : Fin r → ℤ) (hb : B.det ≠ 0) :
    ∀ᶠ D in 𝓝 B, ∀ R : Mat r, R.det ≠ 0 →
      (∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) →
      (∀ k, step a D k = step a (B * R⁻¹) k) →
      difference w a B D = grade w a (B * R⁻¹) - grade w a B := by
  filter_upwards [LowerGauge.eventually_sliceCoordinates a hb] with D hD R hR hl he
  rw [difference, LowerGauge.eq_of_lower_step_eq hb hD.1
    (R.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hR)).ne_zero
    hD.2.1 (LowerGauge.inv_lower hR hl) (fun k => (hD.2.2 k).trans (he k))]

theorem frame_tendsto {d : ℕ} {R : Vec d → Mat r} (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1) :
    Tendsto (fun t => B * (R t)⁻¹) (𝓝 0) (𝓝 B) := by
  have hg : AnalyticAt ℂ (fun t => B * (R t)⁻¹) 0 := AnalyticAt.pi fun i =>
    AnalyticAt.pi (analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const)
      (analytic_inverse_frame (fun j l => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha j) l)
        (by simp [h₀])) i)
  simpa [h₀] using hg.continuousAt.tendsto

end FlagGerm

namespace Variation

open FlagGerm
variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X} (P : M.LocalPlot univ x d)
    {R : Vec d → Mat r}

/-- A polynomial relation on a period plot yields a frame polynomial
which vanishes locally above every point of the base. -/
theorem numerator_germ (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1)
    (hR : ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧
      (∀ i j, V.label j ≤ V.label i → R t i j = (1 : Mat r) i j) ∧
      ∀ l, step V.label (V.H x (P.g t)) l = step V.label (V.H x x * (R t)⁻¹) l)
    (L : Mat r →ₗ[ℂ] Vec k) (p : MvPolynomial (Fin k) ℂ)
    (hp : ∀ᶠ t in 𝓝 0, MvPolynomial.eval
      (L (grade V.weight V.label (V.H x x * (R t)⁻¹) - grade V.weight V.label (V.H x x))) p = 0) :
    ∃ q : Poly r, V.FrameGerm q x 1 x ∧
      ∀ᶠ D in 𝓝 (V.H x x), eval q D = 0 →
        MvPolynomial.eval (L (difference V.weight V.label (V.H x x) D)) p = 0 := by
  let B := V.H x x
  have hb : B.det ≠ 0 := (V.polarized x x (V.covers x)).basis
  have he := entries_difference V.weight V.label hb
  obtain ⟨q,u,hu,hqu⟩ := Fraction.polynomial (he.linear L) p
  refine ⟨q,?_,?_⟩
  · obtain ⟨U,hU,ho,hb'⟩ := mem_nhds_iff.mp (hqu.and (eventually_difference V.weight V.label hb))
    unfold FrameGerm
    apply P.near_of_eventually
    have ht : Tendsto (fun t => B * (R t)⁻¹) (𝓝 0) (𝓝 B) := frame_tendsto ha h₀
    filter_upwards [hR,hp, ht.eventually (ho.mem_nhds hb')] with t h hzero hnear
    rw [one_mul, vanishes_congr h.2.2]
    have hd : (B * (R t)⁻¹).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hb ((R t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.1)).ne_zero
    apply vanishes_of_near hd
    filter_upwards [ho.mem_nhds hnear] with D hD hflag
    obtain ⟨hf,heq⟩ := hU hD
    dsimp only at hf
    rw [←hf, heq _ h.1 h.2.1 hflag, hzero, zero_mul]
  filter_upwards [hqu,(analytic_eval u B).continuousAt.eventually_ne hu] with D he hne hz
  exact (mul_eq_zero.mp (he.trans hz)).resolve_right hne

end Variation
end
end ZilberPink.Coordinates
