import ZilberPink.ArithmeticProjector

/-!
# Lifting independent projected coordinates by regular tangent fields
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ArithmeticKernel

open MinorCorrection Matrix
variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {I J : Type} [Fintype I] [Fintype J] {A : Vec n → Matrix I J ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

variable {K : Type} [Fintype K] {B : Vec n → Matrix K J ℂ}

/-- The image of a regular kernel has constant rank. Selected
coordinates detect the whole image, and their velocities lift by
a regular matrix with columns in the kernel. -/
theorem Regular.projection (hA : Regular C A) (hB : Regular C B) :
    ∃ (k : ℕ) (s : Fin k → K) (L : Vec n → Matrix J (Fin k) ℂ), Regular C L ∧ ∀ᶠ t in 𝓝 0,
      Module.finrank ℂ ((A t).mulVecLin.ker.map (B t).mulVecLin) = k ∧
      (∀ v, (A t).mulVec ((L t).mulVec v) = 0 ∧ (B t).mulVec ((L t).mulVec v) ∘ s = v) ∧
      (∀ w, (A t).mulVec w = 0 → (B t).mulVec w ∘ s = 0 → (B t).mulVec w = 0) := by
  classical
  obtain ⟨H,hH,hp⟩ := hA.projector
  let M := fun t => B t * H t
  have hM : Regular C M := hB.mul hH
  let k := (M 0).rank
  obtain ⟨s,c,hd⟩ := exists_fullRank_minor (M 0)
  let E := (1 : Matrix J J ℂ).submatrix id c
  let D := fun t => (M t).submatrix s c
  have hE : Regular C (fun _ => E) := regular_one.submatrix _ _
  have hD : Regular C D := hM.submatrix s c
  have hi : Regular C (fun t => (D t)⁻¹) := RegularOverAlgebraics.matrix_inv hD C.analytic.continuousAt hd
  let L := fun t => H t * (E * (D t)⁻¹)
  refine ⟨k,s,L,hH.mul (hE.mul hi),?_⟩
  have hc := ((RegularOverAlgebraics.matrix_det hD).analyticAt C.analytic).continuousAt.eventually_ne hd
  filter_upwards [hp,hM.rank,hc] with t ht hr hn
  refine ⟨?_,?_,?_⟩
  · rw [← ht.1,← LinearMap.range_comp,← mulVecLin_mul]
    exact hr
  · intro v
    have hk : (L t).mulVec v ∈ (H t).mulVecLin.range :=
      ⟨(E * (D t)⁻¹).mulVec v,mulVec_mulVec ..⟩
    refine ⟨ht.1.le hk,?_⟩
    have he : ((B t).submatrix s id * H t) * E = D t := by
      ext i j
      simp [Matrix.mul_apply,E,M,D,Matrix.one_apply,mul_ite]
    change ((B t).submatrix s id).mulVec ((H t * (E * (D t)⁻¹)).mulVec v) = v
    rw [mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,he,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mulVec]
  intro w hw hv
  have he : (M t).mulVec w = (B t).mulVec w := by
    rw [show M t = B t * H t from rfl,← mulVec_mulVec,ht.2 w hw]
  rw [← he] at hv ⊢
  exact mulVec_eq_zero_of_selected _ s c hr hn hv

end ArithmeticKernel
end
end ZilberPink.Coordinates
