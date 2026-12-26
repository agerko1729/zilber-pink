import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import ZilberPink.TernaryRigidity.HalfTurns

/-!
# Projectivity from incidence relations in a rational triangle

Intersections on grids determine each rational point from a frame. The finite set
of incidence relations needed for this argument may depend on the point.
-/

/-!
## Finite incidence constraints in a rational triangle

Represent projective points by nonnegative integer triples. Allow
the incidence conditions to hold eventually, separately for each
triple. Pinning one point uses only finitely many conditions
-/

namespace ZilberPink.ProjectiveTriangle
open Filter
abbrev V (A : Type) := A × A × A
abbrev Point := V ℕ
def rot {A : Type} (p : V A) : V A := (p.2.2, p.1, p.2.1)
def lift (K : Type) [Field K] (p : Point) : V K := (p.1, p.2.1, p.2.2)
def scale {K : Type} [Field K] (u : K) (v : V K) : V K := (u*v.1, u*v.2.1, u*v.2.2)
def det {K : Type} [Field K] (a b v : V K) :=
  (a.2.1*b.2.2-a.2.2*b.2.1)*v.1 + (a.2.2*b.1-a.1*b.2.2)*v.2.1 + (a.1*b.2.1-a.2.1*b.1)*v.2.2

variable {K I : Type} [Field K] {l : Filter I} {f : I → Point → V K}

theorem det_rot (a b v : V K) : det (rot a) (rot b) (rot v) = det a b v := by
  dsimp [rot, det]
  ring

def Fixed (l : Filter I) (f : I → Point → V K) (a : Point) : Prop :=
  ∀ᶠ i in l, ∃ u, f i a = scale u (lift K a)

structure Marks (l : Filter I) (f : I → Point → V K) : Prop where
  nz : ∀ a ≠ (0, 0, 0), ∀ᶠ i in l, f i a ≠ (0, 0, 0)
  lines : ∀ a b c, det (lift K a) (lift K b) (lift K c) = 0 →
    ∀ᶠ i in l, det (f i a) (f i b) (f i c) = 0
  X : Fixed l f (1, 0, 0)
  Y : Fixed l f (0, 1, 0)
  O : Fixed l f (0, 0, 1)
  D : Fixed l f (1, 1, 1)

namespace Marks
variable (h : Marks l f)
include h

theorem chord {a b c : Point} (ha : Fixed l f a) (hb : Fixed l f b)
    (hd : det (lift K a) (lift K b) (lift K c) = 0) :
    ∀ᶠ i in l, det (lift K a) (lift K b) (f i c) = 0 := by
  by_cases h₁ : a = (0, 0, 0)
  · simp [h₁, det, lift]
  by_cases h₂ : b = (0, 0, 0)
  · simp [h₂, det, lift]
  filter_upwards [ha, hb, h.nz a h₁, h.nz b h₂, h.lines a b c hd] with i hu hv hn hm he
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  have h₃ : u ≠ 0 := by rintro rfl; simp [hu, scale] at hn
  have h₄ : v ≠ 0 := by rintro rfl; simp [hv, scale] at hm
  rw [hu, hv] at he
  have ht : u*v*det (lift K a) (lift K b) (f i c) = 0 := by
    unfold det scale at *
    linear_combination he
  exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero h₃ h₄)

def twist (f : I → Point → V K) (i : I) (a : Point) := rot (rot (f i (rot a)))

omit h in
theorem twist_fixed (a : Point) : Fixed l (twist f) a ↔ Fixed l f (rot a) := by
  constructor
  · intro ha
    filter_upwards [ha] with i hi
    obtain ⟨u, e⟩ := hi
    exact ⟨u, congrArg rot e⟩
  intro ha
  filter_upwards [ha] with i hi
  obtain ⟨u, e⟩ := hi
  exact ⟨u, congrArg (fun p => rot (rot p)) e⟩

theorem twisted : Marks l (twist f) where
  nz a ha := by
    have hn : rot a ≠ (0, 0, 0) := fun e => ha (congrArg (fun p => rot (rot p)) e)
    filter_upwards [h.nz _ hn] with i hi
    exact fun e => hi (congrArg rot e)
  lines a b c he := by
    have hr : det (lift K (rot a)) (lift K (rot b)) (lift K (rot c)) = 0 :=
      (det_rot (lift K a) (lift K b) (lift K c)).trans he
    simpa only [twist, det_rot] using h.lines _ _ _ hr
  X := (twist_fixed _).mpr h.Y
  Y := (twist_fixed _).mpr h.O
  O := (twist_fixed _).mpr h.X
  D := (twist_fixed _).mpr h.D

theorem unitX : Fixed l f (1, 0, 1) := by
  let c : Point := (1, 0, 1)
  have he := h.chord h.X h.O (c := c) (by simp [c, lift, det])
  have ht := h.chord h.Y h.D (c := c) (by simp [c, lift, det])
  filter_upwards [he, ht] with i e t
  refine ⟨(f i c).2.2, ?_⟩
  simp [lift, det] at e t
  change f i c = scale _ (lift K c)
  simp only [scale, lift, c, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
  exact Prod.ext (by linear_combination t) (Prod.ext (by linear_combination e) rfl)

theorem slope : Fixed l f (1, 1, 0) := (twist_fixed (1, 0, 1)).mp h.twisted.unitX
theorem unitY : Fixed l f (0, 1, 1) := (twist_fixed (1, 1, 0)).mp h.twisted.slope

theorem gridX (n : ℕ) : Fixed l f (n, 0, 1) := by
  induction n with
  | zero => exact h.O
  | succ n ih =>
    let c : Point := (n+1, 1, 1)
    have he := h.chord h.X h.unitY (c := c) (by simp [c, lift, det])
    have ht := h.chord h.slope ih (c := c) (by simp [c, lift, det])
    have hc : Fixed l f c := by
      filter_upwards [he, ht] with i e t
      refine ⟨(f i c).2.2, ?_⟩
      simp [lift, det] at e t
      unfold scale lift
      simp only [c, Nat.cast_add, Nat.cast_one, mul_one] at *
      exact Prod.ext (by linear_combination t - e) (Prod.ext (by linear_combination - e) rfl)
    let d : Point := (n+1, 0, 1)
    have hd := h.chord h.X h.O (c := d) (by simp [d, lift, det])
    have hp := h.chord h.Y hc (c := d) (by simp [d, c, lift, det])
    filter_upwards [hd, hp] with i e t
    refine ⟨(f i d).2.2, ?_⟩
    simp [c, lift, det] at e t
    change f i d = scale _ (lift K d)
    simp only [d, scale, lift, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero] at *
    exact Prod.ext (by linear_combination t) (Prod.ext (by linear_combination e) rfl)

theorem diagonal (n : ℕ) : Fixed l f (n, n, 1) := by
  let c : Point := (n, n, 1)
  have he := h.chord h.D h.O (c := c) (by simp [c, lift, det])
  have ht := h.chord h.Y (h.gridX n) (c := c) (by simp [c, lift, det])
  filter_upwards [he, ht] with i e t
  refine ⟨(f i c).2.2, ?_⟩
  simp [lift, det] at e t
  change f i c = scale _ (lift K c)
  simp only [c, scale, lift, Nat.cast_one, mul_one] at *
  exact Prod.ext (by linear_combination t) (Prod.ext (by linear_combination t - e) rfl)

theorem grid (n m : ℕ) : Fixed l f (n, m, 1) := by
  let c : Point := (n, m, 1)
  have he := h.chord h.X (h.diagonal m) (c := c) (by simp [c, lift, det])
  have ht := h.chord h.Y (h.gridX n) (c := c) (by simp [c, lift, det])
  filter_upwards [he, ht] with i e t
  refine ⟨(f i c).2.2, ?_⟩
  simp [lift, det] at e t
  change f i c = scale _ (lift K c)
  simp only [c, scale, lift, Nat.cast_one, mul_one] at *
  exact Prod.ext (by linear_combination t) (Prod.ext (by linear_combination -e) rfl)

variable [CharZero K]

theorem interior (a b n : ℕ) (hn : n ≠ 0) : Fixed l f (a, b, n) := by
  let c : Point := (a, b, n)
  have h₁ : Fixed l f (1, b, n) := (twist_fixed (b, n, 1)).mp (h.twisted.grid b n)
  have h₂ : Fixed l f (a, 1, n) := (twist_fixed (1, n, a)).mp
    ((twist_fixed (n, a, 1)).mp (h.twisted.twisted.grid n a))
  have he := h.chord h.X h₁ (c := c) (by simp [c, lift, det, mul_comm])
  have ht := h.chord h.Y h₂ (c := c) (by simp [c, lift, det, mul_comm])
  filter_upwards [he, ht] with i e t
  have hN : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨(f i c).2.2 / n, ?_⟩
  simp [lift, det] at e t
  change f i c = scale _ (lift K c)
  simp only [c, scale, lift] at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp
    linear_combination t
  · field_simp
    linear_combination -e
  exact (div_mul_cancel₀ _ hN).symm

theorem fixed (p : Point) (hp : p ≠ (0, 0, 0)) : Fixed l f p := by
  obtain ⟨a, b, c⟩ := p
  by_cases hc : c ≠ 0
  · exact h.interior _ _ _ hc
  by_cases ha : a ≠ 0
  · exact (twist_fixed (b, c, a)).mp (h.twisted.interior b c a ha)
  have hb : b ≠ 0 := by
    intro e
    exact hp (by rw [not_ne_iff.mp ha, e, not_ne_iff.mp hc])
  exact (twist_fixed (b, c, a)).mp
    ((twist_fixed (c, a, b)).mp (h.twisted.twisted.interior c a b hb))

end Marks
end ZilberPink.ProjectiveTriangle

namespace ZilberPink.HalfTurns
open Matrix
variable {K : Type} [Field K]

def cols (a b c : V3 K) : M3 K := fun i => ![a i, b i, c i]

theorem cols_mul (a b c v : V3 K) :
    (cols a b c).mulVec v = v 0 • a + v 1 • b + v 2 • c := by
  ext i
  simp [cols, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

theorem dependent_iff (a b c : V3 K) : Dependent a b c ↔ (cols a b c).det = 0 := by
  rw [←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨u, v, w, hn, he⟩
    refine ⟨![u, v, w], ?_, ?_⟩
    · intro h
      rcases hn with hn|hn|hn
      · exact hn (congrFun h 0)
      · exact hn (congrFun h 1)
      exact hn (congrFun h 2)
    rwa [cols_mul]
  rintro ⟨v, hn, hv⟩
  rw [cols_mul] at hv
  refine ⟨v 0, v 1, v 2, ?_, hv⟩
  by_contra! h
  apply hn
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2

def tuple (a : V3 K) : ProjectiveTriangle.V K := (a 0, a 1, a 2)

theorem det_tuple (a b c : V3 K) : ProjectiveTriangle.det (tuple a) (tuple b) (tuple c) =
    (cols a b c).det := by
  rw [det_fin_three]
  simp [tuple, ProjectiveTriangle.det, cols]
  ring

def seed (K : Type) [Field K] (u : ProjectiveTriangle.Point) : V3 K := ![u.1, u.2.1, u.2.2]

omit [Field K] in
theorem tuple_inj : Function.Injective (tuple : V3 K → _) := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun t => t.2.1) h
  exact congrArg (fun t => t.2.2) h

theorem mul_cols (A : M3 K) (a b c : V3 K) :
    cols (A.mulVec a) (A.mulVec b) (A.mulVec c) = A * cols a b c := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec, cols_mul, cols_mul, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul]

theorem dep_mul (A : M3 K) {a b c : V3 K} (h : Dependent a b c) :
    Dependent (A.mulVec a) (A.mulVec b) (A.mulVec c) := by
  rw [dependent_iff] at h ⊢
  rw [mul_cols, det_mul, h, mul_zero]

end ZilberPink.HalfTurns

namespace ZilberPink.HalfTurns
open Matrix Filter ProjectiveTriangle
noncomputable section
variable {K I : Type} [Field K] [CharZero K] (l : Filter I)
    (f : I → Point → V3 K) (A : I → M3 K)

def Hits (p : Point) : Prop :=
  ∀ᶠ i in l, ∃ u : K, f i p = u • (A i).mulVec (seed K p)

theorem frame_pins (hA : ∀ᶠ i in l, (A i).det ≠ 0)
    (hn : ∀ p ≠ (0, 0, 0), ∀ᶠ i in l, f i p ≠ 0)
    (hd : ∀ p q r, Dependent (seed K p) (seed K q) (seed K r) →
      ∀ᶠ i in l, Dependent (f i p) (f i q) (f i r))
    (hX : Hits l f A (1, 0, 0)) (hY : Hits l f A (0, 1, 0))
    (hO : Hits l f A (0, 0, 1)) (hD : Hits l f A (1, 1, 1))
    (p : Point) (hp : p ≠ (0, 0, 0)) : Hits l f A p := by
  let g := fun i q => tuple ((A i)⁻¹.mulVec (f i q))
  have hs (u : Point) (t : K) : tuple (t • seed K u) = scale t (lift K u) := rfl
  have he (q : Point) : Hits l f A q ↔ Fixed l g q := by
    constructor
    · intro h
      filter_upwards [hA, h] with i hi hh
      obtain ⟨t, ht⟩ := hh
      refine ⟨t, ?_⟩
      unfold g
      rw [ht, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi), one_mulVec, hs]
    intro h
    filter_upwards [hA, h] with i hi hh
    obtain ⟨t, ht⟩ := hh
    have hm := congrArg (A i).mulVec (tuple_inj (ht.trans (hs q t).symm))
    exact ⟨t, by simpa only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), one_mulVec,
      mulVec_smul] using hm⟩
  have H : Marks l g := by
    refine ⟨?_, ?_,(he _).mp hX,(he _).mp hY,(he _).mp hO,(he _).mp hD⟩
    · intro q hq
      filter_upwards [hA, hn q hq] with i hi hh
      intro eq
      have hz : (A i)⁻¹.mulVec (f i q) = 0 := tuple_inj eq
      apply hh
      simpa only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), one_mulVec, mulVec_zero] using
        congrArg (A i).mulVec hz
    intro x y z hl
    have hk : Dependent (seed K x) (seed K y) (seed K z) := by
      rw [dependent_iff,←det_tuple]
      exact hl
    filter_upwards [hd x y z hk] with i ht
    unfold g
    rw [det_tuple,←dependent_iff]
    exact dep_mul _ ht
  exact (he p).mpr (H.fixed p hp)

end
end ZilberPink.HalfTurns

namespace ZilberPink.HalfTurns
open Matrix Filter ProjectiveTriangle
noncomputable section
variable {K : Type} [Field K]
abbrev X : Point := (1, 0, 0)
abbrev Y : Point := (0, 1, 0)
abbrev O : Point := (0, 0, 1)
abbrev D : Point := (1, 1, 1)

def axes (f : Point → V3 K) := cols (f X) (f Y) (f O)
def middle (f : Point → V3 K) := (axes f)⁻¹.mulVec (f D)
def chart (f : Point → V3 K) := axes f * diagonal (middle f)

structure Frame (f : Point → V3 K) : Prop where
  det : (axes f).det ≠ 0
  mid : ∀ i, middle f i ≠ 0

variable {f : Point → V3 K}

theorem Frame.chart_det (h : Frame f) : (chart f).det ≠ 0 := by
  rw [chart, det_mul, det_diagonal]
  exact mul_ne_zero h.det (Finset.prod_ne_zero_iff.mpr fun i _ => h.mid i)

theorem chart_seed (p : Point) :
    (chart f).mulVec (seed K p) =
      (middle f 0 * (p.1:K)) • f X + (middle f 1 * (p.2.1:K)) • f Y + (middle f 2 * (p.2.2:K)) • f O := by
  rw [chart,←mulVec_mulVec, axes, cols_mul]
  simp [mulVec_diagonal, seed]

theorem Frame.chart_hits (h : Frame f) (p : Point) (hp : p = X ∨ p = Y ∨ p = O ∨ p = D) :
    ∃ t : K, f p = t • (chart f).mulVec (seed K p) := by
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨(middle f 0)⁻¹, ?_⟩
    simp [chart_seed, X, smul_smul, h.mid 0]
  · refine ⟨(middle f 1)⁻¹, ?_⟩
    simp [chart_seed, Y, smul_smul, h.mid 1]
  · refine ⟨(middle f 2)⁻¹, ?_⟩
    simp [chart_seed, O, smul_smul, h.mid 2]
  refine ⟨1, ?_⟩
  have he : (diagonal (middle f)).mulVec (seed K D) = middle f := by
    ext i
    fin_cases i <;> simp [mulVec_diagonal, seed]
  rw [one_smul, chart,←mulVec_mulVec, he, middle, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det), one_mulVec]

theorem chart_projective {I : Type} [CharZero K] {l : Filter I} {g : I → Point → V3 K}
    (he : ∀ᶠ i in l, Frame (g i))
    (hn : ∀ p ≠ (0, 0, 0), ∀ᶠ i in l, g i p ≠ 0)
    (hd : ∀ p q r, Dependent (seed K p) (seed K q) (seed K r) →
      ∀ᶠ i in l, Dependent (g i p) (g i q) (g i r))
    (p : Point) (hp : p ≠ (0, 0, 0)) : Hits l g (fun i => chart (g i)) p := by
  have hx (q : Point) (hq : q = X ∨ q = Y ∨ q = O ∨ q = D) : Hits l g (fun i => chart (g i)) q :=
    he.mono fun _ h => h.chart_hits q hq
  exact frame_pins l _ _ (he.mono fun _ h => h.chart_det) hn hd (hx X (by simp)) (hx Y (by simp))
    (hx O (by simp)) (hx D (by simp)) p hp
end
end ZilberPink.HalfTurns
