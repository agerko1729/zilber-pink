import ZilberPink.PointRealizationHom
import ZilberPink.YRRational

/-!
# A rational matrix space preserving a flag centralizes the point Lie algebra

Preserving the opposite flag follows from conjugation of
the whole matrix space. No matrix in it need be invertible.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    {U : Submodule ℂ (Mat r)} (hU : RationalSpace U) (hB : Polarized w a Q B) (h : U ≤ parabolicSpace a B)

include hU hB h in
theorem RationalSpace.commute_torus {X : Mat r} (hx : X ∈ U) (z : ℂ) : Commute (torusOperator w a B z) X := by
  have hf : X ∈ parabolic a B := h hx
  have hg : X.map (starRingEnd ℂ) ∈ parabolic a B := h (hU (starRingAut (R := ℂ)) X hx)
  have hp (p) : piece a (X * B) p ⊆ piece a B p := by
    rw [show piece a (X * B) p = X.mulVec '' piece a B p from columnSpace_mul ..]
    rintro _ ⟨v,hv,rfl⟩
    rw [hB.piece_iff_steps] at hv ⊢
    have he : star (X.mulVec v) = (X.map (starRingEnd ℂ)).mulVec (star v) :=
      funext fun i => (starRingEnd ℂ).map_mulVec X v i
    rw [he]
    exact ⟨hf _ v hv.1,hg _ _ hv.2⟩
  let T := torusOperator w a B z
  let s := fun p : ℤ => z ^ p * (star z) ^ (w - p)
  have ha := (torusOperator_iff w a B hB.basis z T).mp rfl
  simp only [mul_assoc] at ha
  have hh := (column_action_iff a (X * B) T s).mpr fun p v hv =>
    (column_action_iff a B T s).mp ha p v (hp p hv)
  have he : T * (X * B) = (X * B) * Matrix.diagonal (fun j => s (a j)) := by
    ext i j
    simp only [Matrix.mul_diagonal,hh]
  change T * X = X * T
  calc
    T * X = T * (X * B) * B⁻¹ := by rw [mul_assoc,mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis),mul_one]
    _ = X * T := by rw [he,mul_assoc X,mul_assoc X]; rfl

include hU hB h in
theorem RationalSpace.commute_point_lie {X T : Mat r} (hx : X ∈ U) (ht : T ∈ lie (pointGroup w a B)) :
    Commute T X := by
  let S := {A : Mat r | ∀ Y ∈ U, Commute A Y}
  have hG : RationalGroup (frameClosure S) := by
    apply RegularHom.rational_closure
    · exact fun _ _ => Commute.one_left _
    · exact fun _ hA _ hC _ hy => (hA _ hy).mul_left (hC _ hy)
    intro σ A hA Y hY
    have he := congrArg (fun Z : Mat r => Z.map σ) (hA _ (hU σ.symm _ hY)).eq
    have hh : (Y.map σ.symm).map σ = Y := by ext; simp
    change σ.toRingHom.mapMatrix (A * Y.map σ.symm) = σ.toRingHom.mapMatrix (Y.map σ.symm * A) at he
    rw [map_mul,map_mul] at he
    change A.map σ * (Y.map σ.symm).map σ = (Y.map σ.symm).map σ * A.map σ at he
    rwa [hh] at he
  have hu : hodgeTorus w a B ⊆ frameClosure S := by
    intro A hA
    refine ⟨torus_invertible w a B hB.basis hA,subset_affine _ ?_⟩
    obtain ⟨z,_,he⟩ := hA
    rw [(torusOperator_iff w a B hB.basis z _).mpr he]
    exact fun _ hy => hU.commute_torus hB h hy z
  have hg : pointGroup w a B ⊆ (Submodule.span ℂ S : Set (Mat r)) :=
    fun _ hA => affine_mem_span (pointGroup_le _ _ _ hG hu hA).2
  exact Arithmetic.commutes_on_span X (s := S) (fun _ ha => ha X hx) (lie_subset_submodule hg ht)

end ZilberPink.Coordinates
