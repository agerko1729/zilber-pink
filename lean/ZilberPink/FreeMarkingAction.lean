import ZilberPink.FreeMarking

/-!
# Constant changes of a free marking over the coefficient chart
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

def setMark (w : Space d l) (L : Mat r) : Space d l
  | .inr (.inr (i,j)) => L i j
  | i => w i

theorem scalar_mark (w : Space d l) (L : Mat r) : scalarPart (setMark w L) = scalarPart w := rfl

theorem system_mark (w : Space d l) (L : Mat r) (z : ℂ) :
    system d l (setMark w L,z) = system d l (w,z) := rfl

theorem frame_mark (w : Space d l) (L : Mat r) : framePart (setMark w L) = L := rfl

def marked (w : Vec h → Space d l) (z : Vec (h+r*r)) : Space d l :=
  setMark (w (base h r z)) (FrameTuple.matrix h r z)

def changeMark (N : Mat r) (z : Vec (h+r*r)) :=
  pack (base h r z) (FrameTuple.matrix h r z * N)

theorem preserves_base (N : Mat r) (z : Vec (h+r*r)) : base h r (changeMark N z) = base h r z :=
  base_pack _ _

theorem changeMark_analytic (N : Mat r) (z : Vec (h+r*r)) : AnalyticAt ℂ (changeMark N) z := by
  apply analytic_pack (analytic_base h r z)
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (FrameTuple.analytic_matrix h r z i k).fun_mul analyticAt_const

theorem mark_transitive {z y : Vec (h+r*r)} (he : base h r z = base h r y)
    (hz : (FrameTuple.matrix h r z).det ≠ 0) (hy : (FrameTuple.matrix h r y).det ≠ 0) :
    ∃ N : Mat r, N.det ≠ 0 ∧ changeMark N z = y := by
  let L := FrameTuple.matrix h r z
  let N := L⁻¹ * FrameTuple.matrix h r y
  have hN : FrameTuple.matrix h r z * N = FrameTuple.matrix h r y :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hz)
  refine ⟨N,fun hh => hy ?_,?_⟩
  · rw [← hN,det_mul,hh,mul_zero]
  rw [changeMark,he,hN,pack_base_matrix]

theorem marked_regular (hw : ∀ i, RegularOverAlgebraics C.g (fun t => w (base h r (C.g t)) i)) :
    ∀ i, RegularOverAlgebraics C.g (fun t => marked w (C.g t) i) := by
  rintro (i | j | ⟨i,j⟩)
  · exact hw (.inl i)
  · exact hw (.inr (.inl j))
  exact FrameTuple.regular_matrix h r C.g i j

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
