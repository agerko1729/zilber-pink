import ZilberPink.FilteredLie.Fractions
import ZilberPink.Recenter.Transfer
import ZilberPink.Recenter.Split

/-!
# Horizontal isomorphisms of filtered Lie connections
-/

/-!
## Affine charts for filtered Lie connections

Use a single denominator for the flag frame, connection matrices
and bracket. A change from the second chart to the first sends its
flag to the first flag and is horizontal.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix FlagJets.Recenter PlaneVariation
open scoped Topology
noncomputable section
variable {d r : ℕ} {α : Fin r → ℤ}

abbrev Slots (d r : ℕ) := (Unit ⊕ Fin d ⊕ Fin r) × Fin r × Fin r

structure Chart (d r : ℕ) extends Fractions d (Slots d r)

namespace Chart
variable (B : Chart d r)

def S (z : Vec d) : Mat r := fun i j => B.eval z (.inl (), i, j)
def K (z : Vec d) (m : Fin d) : Mat r := fun i j => B.eval z (.inr (.inl m), i, j)
def Jcol (z : Vec d) (k : Fin r) : Mat r := fun i j => B.eval z (.inr (.inr k), i, j)

def J (z : Vec d) : Operation r where
  toFun v := ∑ k, v k • B.Jcol z k
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

def domain : Set (Vec d) := {z | ev z B.den ≠ 0 ∧ (B.S z).det ≠ 0}

end Chart

/-- Preservation of a bilinear operation, in matrix coordinates. -/
def MapsBracket (J K : Operation r) (X : Mat r) : Prop :=
  ∀ v, J (X.mulVec v) * X = X * K v

/-- Pointwise conditions, using absolute affine coordinates. -/
structure GaugeAt (α : Fin r → ℤ) (B C : Chart d r) (X : Vec d → Mat r) (z : Vec d) : Prop where
  det : (X z).det ≠ 0
  flags : ∀ q, step α (B.S z) q = step α (X z * C.S z) q
  bracket : MapsBracket (B.J z) (C.J z) (X z)
  ode : ∀ i, derivativeAt X z (Pi.single i 1) = X z * C.K z i - B.K z i * X z

structure Gauge (α : Fin r → ℤ) (B C : Chart d r) (X : Vec d → Mat r) : Prop where
  rational : ∀ i j, Rational (fun t => X t i j)
  on : ∀ᶠ z in general d, GaugeAt α B C X z

/-- The horizontal frame A takes connection coordinates to flat ones. -/
structure PresentedAt (α : Fin r → ℤ) (J : Operation r) (H A : Vec d → Mat r)
    (B : Chart d r) (z : Vec d) : Prop where
  mem : z ∈ B.domain
  analytic : ∀ i j, AnalyticAt ℂ (fun t => A t i j) z
  det : (A z).det ≠ 0
  flags : ∀ q, step α (A z * B.S z) q = step α (H z) q
  bracket : MapsBracket J (B.J z) (A z)
  ode : ∀ i, derivativeAt A z (Pi.single i 1) = A z * B.K z i

end
end ZilberPink.Coordinates.Descent

/-!
## Uniqueness of a horizontal filtered Lie isomorphism

Undo both frames in one local flat marking. A horizontal matrix
becomes constant there. If the flat ideal is zero, preservation
of the Lie bracket and of the filtration forces identity, even
at a center different from the original splitting point.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix Set Filter AffinePrincipal
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r d : ℕ} {a : Vec d} {A B X : Vec d → Mat r}

private theorem frame_product_at
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) a)
    (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) a) (i j : Fin r) :
    AnalyticAt ℂ (fun z => (A z * B z) i j) a := by
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (ha i k).fun_mul (hb k j)

private theorem frame_inverse_at
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) a)
    (hA : (A a).det ≠ 0) (i j : Fin r) :
    AnalyticAt ℂ (fun z => (A z)⁻¹ i j) a := by
  have h : AnalyticAt ℂ A a := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha i)
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ((analytic_inv_frame_at hA).comp h) i) j

private theorem frame_unit_near
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) a) (hA : (A a).det ≠ 0) :
    ∀ᶠ z in 𝓝 a, IsUnit (A z).det := by
  have h : AnalyticAt ℂ A a := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha i)
  exact ((continuous_id.matrix_det.continuousAt.comp h.continuousAt).eventually_ne hA).mono
    fun _ hz => isUnit_iff_ne_zero.mpr hz

/-- The derivative of the change between frames in the same flat marking. -/
theorem derivativeAt_gauge
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) a) (hA : (A a).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) a) (hB : (B a).det ≠ 0) (v : Vec d) :
    derivativeAt (fun z => (A z)⁻¹ * B z) a v =
      (A a)⁻¹ * B a * ((B a)⁻¹ * derivativeAt B a v) -
        ((A a)⁻¹ * derivativeAt A a v) * ((A a)⁻¹ * B a) := by
  let X := fun z => (A z)⁻¹ * B z
  have hx := frame_product_at (frame_inverse_at ha hA) hb
  have he : (fun z => A z * X z) =ᶠ[𝓝 a] B :=
    (frame_unit_near ha hA).mono fun z hz => mul_nonsing_inv_cancel_left _ _ hz
  have ht := DFunLike.congr_fun (derivativeAt_congr he) v
  rw [derivativeAt_mul (fun i j => (ha i j).differentiableAt) (fun i j => (hx i j).differentiableAt)] at ht
  apply eq_sub_iff_add_eq.mpr
  rw [mul_assoc, mul_assoc ((A a)⁻¹) (B a), mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB), ←ht,
    mul_add, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hA)]

/-- In one flat marking all horizontal maps are locally constant. -/
theorem horizontal_gauge_constant
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) a) (hA : (A a).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) a) (hB : (B a).det ≠ 0)
    (hx : ∀ i j, AnalyticAt ℂ (fun z => X z i j) a)
    (hd : ∀ᶠ z in 𝓝 a, ∀ k, derivativeAt X z (Pi.single k 1) =
      X z * ((B z)⁻¹ * derivativeAt B z (Pi.single k 1)) -
        ((A z)⁻¹ * derivativeAt A z (Pi.single k 1)) * X z) :
    ∀ᶠ z in 𝓝 a, A z * X z * (B z)⁻¹ = A a * X a * (B a)⁻¹ := by
  let T := fun z => A z * X z * (B z)⁻¹
  have ht : ∀ i j, AnalyticAt ℂ (fun z => T z i j) a :=
    frame_product_at (frame_product_at ha hx) (frame_inverse_at hb hB)
  have diff (F : Vec d → Mat r) (hf : ∀ i j, AnalyticAt ℂ (fun z => F z i j) a) :
      ∀ᶠ z in 𝓝 a, ∀ i j, DifferentiableAt ℂ (fun w => F w i j) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hf i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have he : (fun z => T z * B z) =ᶠ[𝓝 a] fun z => A z * X z :=
    (frame_unit_near hb hB).mono fun z hz => by
      change A z * X z * (B z)⁻¹ * B z = A z * X z
      rw [mul_assoc, nonsing_inv_mul _ hz, mul_one]
  have hz : ∀ᶠ z in 𝓝 a, derivativeAt T z = 0 := by
    filter_upwards [diff A ha, diff B hb, diff T ht, diff X hx, frame_unit_near ha hA,
      frame_unit_near hb hB, he.eventuallyEq_nhds, hd] with z ua ub ut ux na nb heq hu
    apply (Pi.basisFun ℂ (Fin d)).ext
    intro k
    rw [Pi.basisFun_apply, LinearMap.zero_apply]
    have hf := DFunLike.congr_fun (derivativeAt_congr heq) (Pi.single k 1)
    rw [derivativeAt_mul ut ub, derivativeAt_mul ua ux, hu k] at hf
    simp only [show T z = A z * X z * (B z)⁻¹ from rfl, mul_sub, mul_assoc, mul_nonsing_inv_cancel_left _ _ na,
      sub_add_cancel, add_eq_left] at hf
    apply ((isUnit_iff_isUnit_det _).mpr nb).mul_right_cancel
    rw [zero_mul]
    exact hf
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp ((diff T ht).and hz)
  filter_upwards [Metric.ball_mem_nhds _ hδ] with t htt
  change T t = T a
  ext i j
  have hv (z : Vec d) (he : z ∈ Metric.ball a δ) : fderiv ℂ (fun w => T w i j) z = 0 := by
    ext v
    change derivativeAt T z v i j = 0
    rw [(h he).2]
    rfl
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hw => ((h hw).1 i j).differentiableWithinAt) hv htt (Metric.mem_ball_self hδ)

section Moving

variable {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {w : (obj p hp).X} (D : V.MonodromySplit (obj p hp).smooth w) (x : part p)
local notation "u" => Subtype.val (back p x)
local notation "U" => D.moving.variation

/-- A constant matrix in the marking at x is tested on the shifted flag germ. -/
theorem moving_flag_identity (hi : D.flatIdeal = ⊥) {T : Mat D.s} (ht : T.det ≠ 0)
    (hb : D.E.PreservesBracket T)
    (hf : ∀ᶠ z in 𝓝 u, T ∈ parabolic (U).label ((U).H x (shift x (z-u)))) :
    T = 1 := by
  let C := obj p hp
  let G := pullSplit (A := C) (B := C) C.M.regular_id D x rfl rfl
  have he (y : part p) : G.moving.variation.H x y = (U).H x y :=
    split_H (A := C) (B := C) C.M.regular_id D x rfl rfl y
  apply G.eq_one_of_flatIdeal_bot (pullSplit_visible (A := C) (B := C) C.M.regular_id D x rfl rfl hi) ht hb
  change (model p).Near x (fun y => T ∈ parabolic (U).label (G.moving.variation.H x y))
  simp only [he, near_iff_shift]
  have hc : Tendsto (fun z : Vec d => z+u) (𝓝 0) (𝓝 u) := by
    simpa using (continuous_id.add (continuous_const (y := u))).tendsto (0 : Vec d)
  simpa only [add_sub_cancel_right] using hc.eventually hf

variable {A B X : Vec d → Mat D.s}

/-- In a common flat marking, a horizontal filtered Lie isomorphism
between two frames must be the classical change of frame.
Bracket preservation need only be checked at the center. -/
theorem moving_gauge_unique (hi : D.flatIdeal = ⊥)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) u) (hA : (A u).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun z => B z i j) u) (hB : (B u).det ≠ 0)
    (hx : ∀ i j, AnalyticAt ℂ (fun z => X z i j) u) (hX : (X u).det ≠ 0)
    (hd : ∀ᶠ z in 𝓝 u, ∀ k, derivativeAt X z (Pi.single k 1) =
      X z * ((B z)⁻¹ * derivativeAt B z (Pi.single k 1)) -
        ((A z)⁻¹ * derivativeAt A z (Pi.single k 1)) * X z)
    (hj : D.E.PreservesBracket (A u * X u * (B u)⁻¹))
    (hf : ∀ᶠ z in 𝓝 u, A z * X z * (B z)⁻¹ ∈ parabolic (U).label ((U).H x (shift x (z-u)))) :
    ∀ᶠ z in 𝓝 u, X z = (A z)⁻¹ * B z := by
  have ht := horizontal_gauge_constant ha hA hb hB hx hd
  have he : A u * X u * (B u)⁻¹ = 1 := by
    apply moving_flag_identity D x hi (mul_det (mul_det hA hX) (inv_det hB)) hj
    filter_upwards [ht, hf] with z h₁ h₂
    rwa [← h₁]
  filter_upwards [ht, frame_unit_near ha hA, frame_unit_near hb hB] with z hz h₁ h₂
  have hk := congrArg (fun R => (A z)⁻¹ * R * B z) (hz.trans he)
  simpa only [mul_assoc, nonsing_inv_mul_cancel_left _ _ h₁, nonsing_inv_mul _ h₂, one_mul, mul_one] using hk

/-- The only horizontal filtered Lie automorphism germ is the identity. -/
theorem moving_gauge_identity (hi : D.flatIdeal = ⊥)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) u) (hA : (A u).det ≠ 0)
    (hx : ∀ i j, AnalyticAt ℂ (fun z => X z i j) u) (hX : (X u).det ≠ 0)
    (hd : ∀ᶠ z in 𝓝 u, ∀ k, derivativeAt X z (Pi.single k 1) =
      X z * ((A z)⁻¹ * derivativeAt A z (Pi.single k 1)) -
        ((A z)⁻¹ * derivativeAt A z (Pi.single k 1)) * X z)
    (hj : D.E.PreservesBracket (A u * X u * (A u)⁻¹))
    (hf : ∀ᶠ z in 𝓝 u, A z * X z * (A z)⁻¹ ∈ parabolic (U).label ((U).H x (shift x (z-u)))) :
    ∀ᶠ z in 𝓝 u, X z = 1 := by
  filter_upwards [moving_gauge_unique D x hi ha hA ha hA hx hX hd hj hf,
    frame_unit_near ha hA] with z hz h
  exact hz.trans (nonsing_inv_mul _ h)

end Moving

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Horizontal changes of filtered Lie charts

Gauges compose in the order of the changes of marking. A classical
frame furnishes a gauge between presentations, and in the absence
of a flat ideal it is the unique possible germ.
-/

namespace ZilberPink.Coordinates.Descent
open Matrix Filter Set FlagJets.Recenter PlaneVariation
open scoped Topology
noncomputable section

variable {d r : ℕ} {J K L : Operation r} {A B : Mat r}

theorem MapsBracket.one (J : Operation r) : MapsBracket J J 1 := by
  intro v
  rw [one_mulVec, mul_one, one_mul]

theorem MapsBracket.mul (ha : MapsBracket J K A) (hb : MapsBracket K L B) :
    MapsBracket J L (A * B) := by
  intro v
  rw [← mulVec_mulVec, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

theorem MapsBracket.inv (ha : MapsBracket J K A) (hA : A.det ≠ 0) :
    MapsBracket K J A⁻¹ := by
  intro v
  have hu := isUnit_iff_ne_zero.mpr hA
  have he := ha (A⁻¹.mulVec v)
  rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at he
  apply ((isUnit_iff_isUnit_det _).mpr hu).mul_right_cancel
  rw [mul_assoc, nonsing_inv_mul _ hu, mul_one, mul_assoc, he, nonsing_inv_mul_cancel_left _ _ hu]

variable {α : Fin r → ℤ} {B C D : Chart d r} {X Y H F G : Vec d → Mat r} {z : Vec d}

theorem GaugeAt.one (α : Fin r → ℤ) (B : Chart d r) (z : Vec d) :
    GaugeAt α B B (fun _ => 1) z := by
  refine ⟨by simp, by simp, MapsBracket.one _, fun k => ?_⟩
  rw [one_mul, mul_one, sub_self]
  ext i j
  simp [derivativeAt]

theorem GaugeAt.mul (hx : GaugeAt α B C X z) (hy : GaugeAt α C D Y z)
    (ux : ∀ i j, DifferentiableAt ℂ (fun t => X t i j) z)
    (uy : ∀ i j, DifferentiableAt ℂ (fun t => Y t i j) z) :
    GaugeAt α B D (fun t => X t * Y t) z := by
  refine ⟨mul_det hx.det hy.det, ?_, hx.bracket.mul hy.bracket, ?_⟩
  · intro q
    rw [mul_assoc, hx.flags q]
    exact step_mul_congr (X z) (hy.flags q)
  intro k
  rw [derivativeAt_mul ux uy, hx.ode, hy.ode]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

theorem PresentedAt.connection (h : PresentedAt α J H F B z) (k : Fin d) :
    (F z)⁻¹ * derivativeAt F z (Pi.single k 1) = B.K z k := by
  rw [h.ode, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.det)]

/-- The classical transition in a common local flat marking. -/
theorem GaugeAt.of_presented (hf : PresentedAt α J H F B z) (hg : PresentedAt α J H G C z) :
    GaugeAt α B C (fun t => (F t)⁻¹ * G t) z := by
  refine ⟨mul_det (inv_det hf.det) hg.det, ?_, (hf.bracket.inv hf.det).mul hg.bracket, ?_⟩
  · intro q
    have he := step_mul_congr (F z)⁻¹ ((hf.flags q).trans (hg.flags q).symm)
    rwa [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hf.det), ← mul_assoc] at he
  intro k
  rw [derivativeAt_gauge hf.analytic hf.det hg.analytic hg.det, hf.connection, hg.connection]

/-- Transport a presentation to another local flat marking. -/
theorem PresentedAt.remark (hf : PresentedAt α J H F B z) (e : RationalChange r)
    (hb : MapsBracket K J e.l) {H' : Vec d → Mat r}
    (he : ∀ q, step α (e.l * H z) q = step α (H' z) q) :
    PresentedAt α K H' (fun t => e.l * F t) B z := by
  refine ⟨hf.mem, ?_, mul_det e.det_left_ne_zero hf.det, ?_, hb.mul hf.bracket, ?_⟩
  · intro i j
    simp_rw [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.fun_mul (hf.analytic k j)
  · intro q
    rw [mul_assoc, step_mul_congr e.l (hf.flags q), he]
  intro k
  have hz : derivativeAt (fun _ : Vec d => e.l) z (Pi.single k 1) = 0 := by
    ext i j
    simp [derivativeAt]
  rw [derivativeAt_mul (c := fun _ => e.l) (fun _ _ => differentiableAt_const _)
    (fun i j => (hf.analytic i j).differentiableAt), hz, zero_mul, add_zero, hf.ode, mul_assoc]

theorem GaugeAt.flat_flags (h : GaugeAt α B C X z)
    (hf : PresentedAt α J H F B z) (hg : PresentedAt α J H G C z) :
    F z * X z * (G z)⁻¹ ∈ parabolic α (H z) := by
  intro q v hv
  have he := step_mul_congr (F z * X z * (G z)⁻¹) (hg.flags q)
  rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hg.det),
    mul_assoc, ← step_mul_congr (F z) (h.flags q), hf.flags q] at he
  rw [he, step_mul]
  exact mem_image_of_mem _ hv

end
noncomputable section

open AffinePrincipal FlagJets

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {w : (obj p hp).X} (D : V.MonodromySplit (obj p hp).smooth w) (x : part p)
    {B C : Chart d D.s} {F G X : Vec d → Mat D.s}

local notation "a" => Subtype.val (back p x)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ
local notation "H" => fun z => D.moving.variation.H x (shift x (z - a))

set_option maxHeartbeats 800000 in
/-- On a neighborhood presented in a common flat marking there is
a unique analytic gauge if the moving adjoint has no flat ideal. -/
theorem PresentedAt.moving_unique (hi : D.flatIdeal = ⊥)
    (hf : ∀ᶠ z in 𝓝 a, PresentedAt (U).label J (H) F B z)
    (hg : ∀ᶠ z in 𝓝 a, PresentedAt (U).label J (H) G C z)
    (hx : ∀ i j, AnalyticAt ℂ (fun z => X z i j) a)
    (hu : ∀ᶠ z in 𝓝 a, GaugeAt (U).label B C X z) :
    ∀ᶠ z in 𝓝 a, X z = (F z)⁻¹ * G z := by
  have f := hf.self_of_nhds
  have g := hg.self_of_nhds
  have h := hu.self_of_nhds
  refine moving_gauge_unique D x hi f.analytic f.det g.analytic g.det hx h.det ?_ ?_ ?_
  · filter_upwards [hf, hg, hu] with z hz ht hs k
    rw [hz.connection, ht.connection, hs.ode]
  · have he := (f.bracket.mul h.bracket).mul (g.bracket.inv g.det)
    intro v y
    rw [← D.E.adjoint_mulVec, ← D.E.adjoint_mulVec, mulVec_mulVec, mulVec_mulVec, he]
  filter_upwards [hf, hg, hu] with z hz ht hs
  exact hs.flat_flags hz ht

theorem PresentedAt.moving_identity (hi : D.flatIdeal = ⊥)
    (hf : ∀ᶠ z in 𝓝 a, PresentedAt (U).label J (H) F B z)
    (hx : ∀ i j, AnalyticAt ℂ (fun z => X z i j) a)
    (hu : ∀ᶠ z in 𝓝 a, GaugeAt (U).label B B X z) :
    ∀ᶠ z in 𝓝 a, X z = 1 := by
  filter_upwards [PresentedAt.moving_unique D x hi hf hf hx hu, hf] with z hz ht
  exact hz.trans (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.det))

end
end ZilberPink.Coordinates.Descent

/-!
## Rational changes of chart

Inversion and composition preserve the gauge equations on a dense
open subset. Congruence uses equality near each general point so
that derivatives are independent of the representative.
-/

namespace ZilberPink.Coordinates.Descent
open Matrix Filter FlagJets.Recenter
open scoped Topology
noncomputable section

variable {d r : ℕ} {α : Fin r → ℤ} {B C D : Chart d r} {X Y : Vec d → Mat r} {z : Vec d}

theorem GaugeAt.congr (h : GaugeAt α B C X z) (he : X =ᶠ[𝓝 z] Y) : GaugeAt α B C Y z := by
  obtain ⟨hn, hf, hb, hd⟩ := h
  rw [derivativeAt_congr he] at hd
  rw [he.self_of_nhds] at hn hf hb hd
  exact ⟨hn, hf, hb, hd⟩

theorem GaugeAt.inv (h : GaugeAt α B C X z)
    (hx : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z) :
    GaugeAt α C B (fun t => (X t)⁻¹) z := by
  have hu := isUnit_iff_ne_zero.mpr h.det
  refine ⟨inv_det h.det, ?_, h.bracket.inv h.det, ?_⟩
  · intro q
    rw [step_mul_congr (X z)⁻¹ (h.flags q), nonsing_inv_mul_cancel_left _ _ hu]
  intro k
  have he := derivativeAt_gauge (B := fun _ => 1) hx h.det (fun _ _ => analyticAt_const)
    (by simp) (Pi.single k 1)
  have hz : derivativeAt (fun _ : Vec d => (1 : Mat r)) z (Pi.single k 1) = 0 := by
    ext i j
    simp [derivativeAt]
  simp only [mul_one, hz, mul_zero, zero_sub] at he
  rw [he, h.ode, mul_sub, sub_mul, nonsing_inv_mul_cancel_left _ _ hu, mul_assoc, mul_assoc,
    mul_nonsing_inv _ hu, mul_one, neg_sub]

theorem Gauge.congr (h : Gauge α B C X) (he : X =ᶠ[general d] Y) : Gauge α B C Y :=
  ⟨RationalMat.congr h.rational he, (h.on.and (general_nhds he)).mono fun _ hz => hz.1.congr hz.2⟩

theorem Gauge.one (α : Fin r → ℤ) (B : Chart d r) :
    Gauge α B B (fun _ => 1) :=
  ⟨RationalMat.one, .of_forall (GaugeAt.one α B)⟩

theorem Gauge.mul (h : Gauge α B C X) (k : Gauge α C D Y) :
    Gauge α B D (fun t => X t * Y t) := by
  refine ⟨RationalMat.mul h.rational k.rational, ?_⟩
  filter_upwards [h.on, k.on, RationalMat.analytic h.rational, RationalMat.analytic k.rational]
    with z hz kz hx hy
  exact hz.mul kz (fun i j => (hx i j).differentiableAt) (fun i j => (hy i j).differentiableAt)

theorem Gauge.inv (h : Gauge α B C X) : Gauge α C B (fun t => (X t)⁻¹) :=
  ⟨RationalMat.inv h.rational, (h.on.and (RationalMat.analytic h.rational)).mono fun _ hz => hz.1.inv hz.2⟩

variable {J : PlaneVariation.Operation r} {H F G : Vec d → Mat r}

theorem PresentedAt.congr (h : PresentedAt α J H F B z) (he : F =ᶠ[𝓝 z] G) :
    PresentedAt α J H G B z := by
  obtain ⟨hm, ha, hn, hf, hb, hd⟩ := h
  rw [derivativeAt_congr he] at hd
  rw [he.self_of_nhds] at hn hf hb hd
  refine ⟨hm, ?_, hn, hf, hb, hd⟩
  intro i j
  exact (ha i j).congr (he.mono fun t ht => congrArg (fun T : Mat r => T i j) ht)

theorem PresentedAt.mul (hf : PresentedAt α J H F B z) (hx : GaugeAt α B C X z)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z) (hc : z ∈ C.domain) :
    PresentedAt α J H (fun t => F t * X t) C z := by
  refine ⟨hc, ?_, mul_det hf.det hx.det, ?_, hf.bracket.mul hx.bracket, ?_⟩
  · intro i j
    simp_rw [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hf.analytic i k).fun_mul (ha k j)
  · intro q
    rw [mul_assoc, ← step_mul_congr _ (hx.flags q), hf.flags q]
  intro k
  rw [derivativeAt_mul (fun i j => (hf.analytic i j).differentiableAt)
    (fun i j => (ha i j).differentiableAt), hx.ode, hf.ode, mul_sub, mul_assoc, sub_add_cancel,
    mul_assoc]

end
end ZilberPink.Coordinates.Descent

/-!
## Testing and specializing a rational gauge

In the bracket equation it suffices to compare the coordinate vectors.
The connection equation uses one partial derivative in each coordinate.
This gives finitely many rational identities on the principal open.
-/

namespace ZilberPink.Coordinates.Descent

open Filter Matrix FlagJets.Recenter PlaneVariation
open scoped Topology
noncomputable section

variable {d r : ℕ} {α : Fin r → ℤ} {B C : Chart d r} {X : Vec d → Mat r} {z : Vec d}

theorem bracket_columns (J : Operation r) (C : Chart d r) (A : Mat r) (z : Vec d) :
    MapsBracket J (C.J z) A ↔ ∀ i, J (A.col i) * A = A * C.Jcol z i := by
  constructor
  · intro h i
    have hi : C.J z (Pi.single i 1) = C.Jcol z i := by
      change (∑ k, (Pi.single i 1 : Vec r) k • C.Jcol z k) = _
      simp [Pi.single_apply, ite_smul]
    simpa only [mulVec_single_one, hi] using h (Pi.single i 1)
  intro h v
  change J (A.mulVec v) * A = A * (∑ i, v i • C.Jcol z i)
  rw [Fuchsian.FilteredLine.LineJet.columns, map_sum, Finset.sum_mul, Finset.mul_sum]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, h]

private theorem continuous_frame (ha : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z) :
    ContinuousAt X z :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt

/-- A rational change of frame satisfying the gauge conditions in one
neighborhood satisfies them on a dense arithmetic open. -/
theorem Gauge.of_germ (hr : RationalMat X) (ha : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z)
    (hb : z ∈ B.domain) (hc : z ∈ C.domain) (he : ∀ᶠ t in 𝓝 z, GaugeAt α B C X t) :
    Gauge α B C X := by
  have hS (D : Chart d r) : RationalMat D.S := fun i j => D.rational (.inl (), i, j)
  have hK (D : Chart d r) (i) : RationalMat (fun t => D.K t i) :=
    fun j k => D.rational (.inr (.inl i), j, k)
  have hJ (D : Chart d r) (i) : RationalMat (fun t => D.Jcol t i) :=
    fun j k => D.rational (.inr (.inr i), j, k)
  have hd : Continuous (fun M : Mat r => M.det) := continuous_id.matrix_det
  have hn := hr.det.ne_general (hd.continuousAt.comp (continuous_frame ha)) he.self_of_nhds.det
  have hdS (D : Chart d r) (h : z ∈ D.domain) : ∀ᶠ t in general d, (D.S t).det ≠ 0 :=
    (hS D).det.ne_general (hd.continuousAt.comp (continuous_frame
      (fun i j => D.analyticAt h.1 (.inl (), i, j)))) h.2
  have hs := (hS B).steps_general (hr.mul (hS C)) (hdS B hb)
    ((hn.and (hdS C hc)).mono fun _ h => mul_det h.1 h.2) (he.mono fun _ h => h.flags)
  have hj (i) : ∀ᶠ t in general d, B.J t ((X t).col i) * X t = X t * C.Jcol t i := by
    have hl : RationalMat (fun t => B.J t ((X t).col i)) :=
      RationalMat.sum fun k => (hJ B k).smul (hr k i)
    exact (hl.mul hr).eq_general (hr.mul (hJ C i))
      (he.mono fun t h => (bracket_columns _ C _ t).mp h.bracket i)
  have ho (i) : ∀ᶠ t in general d,
      derivativeAt X t (Pi.single i 1) = X t * C.K t i - B.K t i * X t := by
    have hl : RationalMat (fun t => derivativeAt X t (Pi.single i 1)) := fun j k => (hr j k).slope i
    exact hl.eq_general ((hr.mul (hK C i)).sub ((hK B i).mul hr)) (he.mono fun _ h => h.ode i)
  refine ⟨hr, ?_⟩
  filter_upwards [hn, hs, eventually_all.mpr hj, eventually_all.mpr ho] with t hn hs hj ho
  exact ⟨hn, hs, (bracket_columns _ _ _ _).mpr hj, ho⟩

/-- The pointwise conditions hold where the representative is analytic
and invertible and both charts are defined. -/
theorem Gauge.specialize (h : Gauge α B C X) (ha : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z)
    (hn : (X z).det ≠ 0) (hb : z ∈ B.domain) (hc : z ∈ C.domain) : GaugeAt α B C X z := by
  have hX := continuous_frame ha
  have hS (D : Chart d r) (hd : z ∈ D.domain) : ContinuousAt D.S z :=
    continuous_frame (fun i j => D.analyticAt hd.1 (.inl (), i, j))
  have hK (D : Chart d r) (hd : z ∈ D.domain) (i) : ContinuousAt (fun t => D.K t i) z :=
    continuous_frame (fun j k => D.analyticAt hd.1 (.inr (.inl i), j, k))
  have hJ (D : Chart d r) (hd : z ∈ D.domain) (i) : ContinuousAt (fun t => D.Jcol t i) z :=
    continuous_frame (fun j k => D.analyticAt hd.1 (.inr (.inr i), j, k))
  refine ⟨hn, steps_at (h.on.mono fun _ h => h.flags) (hS B hb) (hX.mul (hS C hc)) hb.2 (mul_det hn hc.2),
    (bracket_columns _ _ _ _).mpr fun i => ?_, fun i => ?_⟩
  · have hl : ContinuousAt (fun t => B.J t ((X t).col i)) z :=
      tendsto_finsetSum Finset.univ fun k _ => (ha k i).continuousAt.smul (hJ B hb k)
    exact general_at (h.on.mono fun t h => (bracket_columns _ C _ t).mp h.bracket i)
      (hl.mul hX) (hX.mul (hJ C hc i))
  have hl : ContinuousAt (fun t => derivativeAt X t (Pi.single i 1)) z :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k =>
      (ha j k).fderiv.continuousAt.clm_apply continuousAt_const
  exact general_at (h.on.mono fun _ h => h.ode i) hl ((hX.mul (hK C hc i)).sub ((hK B hb i).mul hX))

end
end ZilberPink.Coordinates.Descent
