import ZilberPink.GlobalCounts.Projectors

/-!
# Samples in a punctured polydisk

Use a scaled separating Lie projector and the reciprocals of the logarithms as
coordinates. The scaling factor is the only fixed parameter. An
analytic branch through a sample recovers the local filtration.
-/

namespace ZilberPink.Coordinates.ManyDisk
open Matrix JointCusp HodgeMinors EndHodge GradeProjection Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

abbrev Disk (k d : ℕ) := Vec k × Vec d
abbrev Sample (k d r : ℕ) := Disk k d × Mat (r * r) × Vec k × ℂ

variable {A : ModelObj} {k d r : ℕ} {V : Variation A.M r} {f : Disk k d → A.X}

def logValue (u : Vec k) : Vec k := fun i => (u i)⁻¹ / turn

def branch (u t a : ℂ) := u⁻¹ / turn + Complex.log (a / t) / turn

theorem branch_at (u : ℂ) {t : ℂ} (ht : t ≠ 0) : branch u t t = u⁻¹ / turn := by
  simp [branch, ht]

theorem analytic_branch (u : ℂ) {t : ℂ} (ht : t ≠ 0) : AnalyticAt ℂ (branch u t) t :=
  analyticAt_const.add (((analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq
    (analyticAt_id.div_const (c := t)) (div_self ht)).div_const)

theorem exp_branch {u t a : ℂ} (he : Complex.exp (u⁻¹) = t) (ha : a ≠ 0) :
    Complex.exp (turn * branch u t a) = a := by
  have ht : t ≠ 0 := he ▸ Complex.exp_ne_zero _
  rw [branch, mul_add, mul_div_cancel₀ _ turn_ne, mul_div_cancel₀ _ turn_ne,
    Complex.exp_add, he, Complex.exp_log (div_ne_zero ha ht), mul_div_cancel₀ _ ht]

def lifted (z : Vec k) (x : Disk k d) : Disk k d := (z, x.2)

def place (P : V.PowerCusp f) (x : Disk k d) := f (power P.m x.1, x.2)

/-- Samples remember all reciprocal logarithms and one common scaling factor. -/
def domain (P : V.PowerCusp f) (Y : Subvariety A.X) (j : Fin A.n) (ψ : Disk k d → Vec A.n)
    (R : ℝ) : Set (Sample k d r) := {s |
  (∀ i, s.2.2.1 i ≠ 0 ∧ Complex.exp ((s.2.2.1 i)⁻¹) = s.1.1 i ∧ |((s.2.2.1 i)⁻¹).im| ≤ R) ∧
  s.2.2.2 ≠ 0 ∧
  ZilberPink.point (place P s.1) ∈ optima V.data.e (inside (Y : Set A.X)) ∧
  (∀ᶠ x in 𝓝 s.1, A.M.rep (place P x) j ≠ 0 ∧ A.M.chart j (place P x) = ψ x) ∧
  Function.Injective (fderiv ℂ ψ s.1) ∧
  ∃ (ha : lifted (logValue s.2.2.1) s.1 ∈ region k d) (M : P.SeparatingProjector Y ha),
    s.2.1 = s.2.2.2 • M.val}

def param (s : Sample k d r) : Vec 1 := fun _ => s.2.2.2

theorem down_logValue {u t : Vec k} (h : ∀ i, Complex.exp ((u i)⁻¹) = t i) : down (logValue u) = t := by
  funext i
  change Complex.exp (turn * ((u i)⁻¹ / turn)) = _
  rw [mul_div_cancel₀ _ turn_ne, h]

theorem value_lifted (P : V.PowerCusp f) {x : Disk k d} {z : Vec k} (he : down z = x.1) :
    P.value (lifted z x) = place P x := by
  simp only [Variation.PowerCusp.value, lifted, he, place]

def Frames (P : V.PowerCusp f) (x : Disk k d) : Prop :=
  ∀ z : Vec k, down z = x.1 → ∀ i,
    step V.label (JointCusp.action P.N z * P.F x) i = step V.label (P.H (lifted z x)) i

theorem near_frames (P : V.PowerCusp f) : ∀ᶠ x in 𝓝 0, Frames P x := P.unwinds.branches

theorem Frames.iff {P : V.PowerCusp f} {x : Disk k d} (hx : Frames P x)
    {z : Vec k} (hz : down z = x.1) (M : Mat (r * r)) :
    Preserves M V.label (JointCusp.action P.N z * P.F x) ↔ Preserves M V.label (P.H (lifted z x)) := by
  simp only [Preserves, parabolicSpace_eq_of_step_eq (hx _ hz)]

end
end ZilberPink.Coordinates.ManyDisk
