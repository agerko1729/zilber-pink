import ZilberPink.ArithmeticKernel

/-!
# A regular projector onto the kernel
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

variable {K : Type} [Fintype K] {B : Vec n → Matrix J K ℂ}

omit [Fintype I] [Fintype K] in
theorem Regular.mul (hA : Regular C A) (hB : Regular C B) : Regular C (fun t => A t * B t) :=
  fun i j => RegularOverAlgebraics.sum _ fun k => (hA i k).mul (hB k j)

omit [Fintype I] [Fintype J] in
theorem Regular.submatrix {U V : Type} (hA : Regular C A) (a : U → I) (b : V → J) :
    Regular C (fun t => (A t).submatrix a b) := fun i j => hA (a i) (b j)

variable [DecidableEq J]

omit [Fintype J] in
theorem regular_one : Regular C (fun _ => (1 : Matrix J J ℂ)) := by
  intro i j
  simp only [Matrix.one_apply]
  split_ifs
  · simpa using regular_rat (C := C) 1
  simpa using regular_rat (C := C) 0

/-- The projector has regular entries over the algebraic numbers on
the arithmetic chart. It need not be an orthogonal projector. -/
theorem Regular.projector (hA : Regular C A) :
    ∃ H : Vec n → Matrix J J ℂ, Regular C H ∧ ∀ᶠ t in 𝓝 0,
      (H t).mulVecLin.range = (A t).mulVecLin.ker ∧
        ∀ v, (A t).mulVec v = 0 → (H t).mulVec v = v := by
  obtain ⟨s,c,hd⟩ := exists_fullRank_minor (A 0)
  let E := (1 : Matrix J J ℂ).submatrix id c
  let D := fun t => (A t).submatrix s c
  let R := fun t => (A t).submatrix s id
  let H := fun t => 1 - E * (D t)⁻¹ * R t
  have hE : Regular C (fun _ => E) := regular_one.submatrix _ _
  have hD : Regular C D := hA.submatrix s c
  have hR : Regular C R := hA.submatrix s id
  have hi : Regular C (fun t => (D t)⁻¹) := RegularOverAlgebraics.matrix_inv hD C.analytic.continuousAt hd
  have hH : Regular C H := fun i j => regular_sub (regular_one i j) ((hE.mul hi |>.mul hR) i j)
  refine ⟨H,hH,?_⟩
  have hc := ((RegularOverAlgebraics.matrix_det hD).analyticAt C.analytic).continuousAt.eventually_ne hd
  filter_upwards [hA.rank,hc] with t ht hn
  have he : R t * E = D t := by
    ext i j
    simp [Matrix.mul_apply,E,R,D,Matrix.one_apply,mul_ite]
  have hk : R t * H t = 0 := by
    rw [show H t = 1 - E * (D t)⁻¹ * R t from rfl,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,he,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mul,sub_self]
  have hv (v : J → ℂ) (h : (A t).mulVec v = 0) : (H t).mulVec v = v := by
    have hz : (R t).mulVec v = 0 := congrArg (fun w => w ∘ s) h
    rw [show H t = 1 - E * (D t)⁻¹ * R t from rfl,sub_mulVec,one_mulVec,← mulVec_mulVec,hz,mulVec_zero,sub_zero]
  refine ⟨le_antisymm ?_ (fun v h => ⟨v,hv v h⟩),hv⟩
  rintro _ ⟨v,rfl⟩
  apply mulVec_eq_zero_of_selected _ s c ht hn
  change (R t).mulVec ((H t).mulVec v) = 0
  rw [mulVec_mulVec,hk,zero_mulVec]

end ArithmeticKernel
end
end ZilberPink.Coordinates
