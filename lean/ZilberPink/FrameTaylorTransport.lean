import ZilberPink.FrameTaylorRegister
import ZilberPink.FrameTaylorShift

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover FrameTaylor
namespace Frame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)

section Register
variable {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

def cauchyTransport (x y : M.Ω) (d l : ℕ) : Matrix (Modes I d) (Modes I d) ℂ :=
  transport (M.π x).val (M.π y).val (A.jet ρ x false) (A.jet ρ y true) d l

def germ (x : M.Ω) (b : Bool) (t : ℂ) : Matrix I I ℂ :=
  A.register ρ b ((M.S.A.chart x).lift ((M.π x).val+t))

theorem cauchyTransport_apply (x y : M.Ω) (d l : ℕ) (v : Modes I d → ℂ) :
    let p := (M.π x).val
    let q := (M.π y).val
    let V := read d (fun z => (A.germ ρ x false z).mulVec (polynomial v z))
    let W := read l (fun z => (A.germ ρ y true z).mulVec (polynomial V ((q-p)+z)))
    (A.cauchyTransport ρ x y d l).mulVec v = read d (fun z => polynomial W ((p-q)+z)) :=
  transport_read _ _ _ _ (A.register_analytic ρ x false) (A.register_analytic ρ y true) v l

end Register

/-- One set of finite-place constants works for all lifts of the
fixed algebraic centers, register sizes, and two truncation lengths. -/
theorem transport_denominator {T : Finset ℂ} (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I) (x y : M.Ω),
      (M.π x).val ∈ T → (M.π y).val ∈ T → ∀ d l,
        MatrixClears L N (2*(d+l)) (A.cauchyTransport ρ x y d l) := by
  obtain ⟨L,N,hL,hN,hc,hg⟩ := A.taylor hT
  refine ⟨L,N,hL,hN,fun I _ _ ρ x y hx hy d l => ?_⟩
  exact transport_clears (hc _ hx) (hc _ hy) (A.clears_jet ρ x false (hg _ hx))
    (A.clears_jet ρ y true (hg _ hy)) d l

theorem transport_finite_places {T : Finset ℂ} (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    ∃ (L : FieldOfConstants) (_ : NumberField L) (N : ℕ), 0 < N ∧
      {w : NumberField.FinitePlace L | w (N:L) ≠ 1}.Finite ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I) (x y : M.Ω),
      (M.π x).val ∈ T → (M.π y).val ∈ T → ∀ d l i j,
        ∃ a : L, (a:ℂ) = A.cauchyTransport ρ x y d l i j ∧
          ∀ w : NumberField.FinitePlace L, w a ≤ (w (N:L))⁻¹ ^ (2*(d+l)) := by
  obtain ⟨L,N,hL,hN,hg⟩ := A.transport_denominator hT
  haveI := hL
  exact ⟨L,hL,N,hN,finite_exceptions L N hN,fun I _ _ ρ x y hx hy d l i j =>
    (hg I ρ x y hx hy d l i j).places hN⟩

end Frame
end
end ZilberPink.ArithmeticFrame
