import ZilberPink.PrescribedPunctures
import ZilberPink.ParallelMark
import ZilberPink.ParallelBudget

/-!
# Arithmetic equations for a prescribed curve over a punctured line
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

/-- Record equations for the curve in the indicated chart, with
the line coordinate adjoined. The pole need only work on the
zero set of the equations. -/
structure PrescribedCurve (n : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  [irr : IrreducibleSpace X]
  M : ProjectiveModel X n
  P : Finset ℂ
  G : M.CurveProjection P
  arithmetic : G.Arithmetic
  J : CoeffField
  [number : NumberField J]
  eqs : Finset (Pol (n+1))
  pole : Pol (n+1)
  coeff : ∀ f ∈ eqs, ∀ e, f.coeff e ∈ J
  denom : ∀ e, pole.coeff e ∈ J
  range_eq : ∀ v, v ∈ range G.planeModel.F.pos ↔ v 0 ∉ P ∧ ∀ p ∈ eqs, MvPolynomial.eval v p = 0
  open_eq : ∀ v, (∀ p ∈ eqs, MvPolynomial.eval v p = 0) → (v 0 ∉ P ↔ MvPolynomial.eval v pole ≠ 0)

attribute [instance] PrescribedCurve.top PrescribedCurve.irr PrescribedCurve.number

namespace PrescribedCurve

variable {n : ℕ} (C : PrescribedCurve n)

scoped instance : PathConnectedSpace C.G.planeModel.Ω := C.M.pathConnected_points

abbrev base := C.G.planeModel.F.affine
def complexity := max C.P.card C.G.planeModel.S.degree

theorem range_pos : range C.G.planeModel.F.pos = C.base := by
  ext v
  exact ⟨by rintro ⟨w,rfl⟩; exact C.G.planeModel.F.pos_mem w,fun h => C.G.planeModel.F.realized ⟨v,h⟩⟩

theorem equations (v : Vec (n+1)) :
    v ∈ C.base ↔ MvPolynomial.eval v C.pole ≠ 0 ∧ ∀ p ∈ C.eqs, MvPolynomial.eval v p = 0 := by
  rw [← C.range_pos,C.range_eq]
  exact and_congr_left (C.open_eq v)

theorem finite_fiber (t : ℂ) : {v ∈ C.base | v 0 = t}.Finite := by
  by_cases ht : t ∈ C.P
  · rw [show {v ∈ C.base | v 0 = t} = ∅ from eq_empty_iff_forall_notMem.mpr (by
      rintro v ⟨hv,rfl⟩
      exact ((C.range_eq _).mp (C.range_pos.symm ▸ hv)).1 ht)]
    exact finite_empty
  let w : punctured C.P := ⟨t,ht⟩
  apply ((C.G.planeModel.S.size w).1.image C.G.planeModel.F.pos).subset
  rintro v ⟨hv,he⟩
  obtain ⟨x,rfl⟩ := C.range_pos.symm ▸ hv
  exact ⟨x,Subtype.ext he,rfl⟩

theorem uniform_alphabet (m : ℕ) : ∃ t, ∀ n (C : PrescribedCurve n), C.complexity ≤ m → ∀ x : C.X,
    ∃ S : Set (C.M.Loops x), S.Finite ∧ Submonoid.closure S = ⊤ ∧ S.ncard ≤ t := by
  obtain ⟨k,hk⟩ := punctured_uniform_rank m
  refine ⟨2*(m*k),fun _ C h x => ?_⟩
  let G := C.G.planeModel
  let z : G.Ω := C.M.point x
  haveI := punctured_fg _ (G.π z)
  obtain ⟨hf,he⟩ := G.S.size (G.π z)
  obtain ⟨S,hS,hs,ht⟩ := alphabet_of_finite_cover G.S.cover z hf
  rw [he] at ht
  exact ⟨S,hS,hs,ht.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ((le_max_right ..).trans h)
    (hk _ ((le_max_left ..).trans h) _)))⟩

end PrescribedCurve
end
end ZilberPink.Coordinates
