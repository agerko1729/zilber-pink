import ZilberPink.ABRRestriction
import ZilberPink.DetectorWeight

/-!
# The induced filtration on polynomial functions

The domain of the restriction map is a sum of tensor
powers padded by a trivial summand. In the basis given
by the frame, its first indices are sums of at most d
original indices. Take the image filtration on the quotient.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Module
noncomputable section

variable {r d : ℕ} (G : Set (Mat r)) (a : Fin r → ℤ) (B : Mat r)

def radius : ℕ := Finset.univ.sup fun i => (a i).natAbs

theorem abs_firstIndex_le (i : Word r d 1) : |firstIndex a i| ≤ (radius a * d : ℕ) := by
  have h (j : Option (Fin r)) : |j.elim 0 a| ≤ (radius a : ℤ) := by
    cases j with
    | none => simp
    | some j =>
      rw [Option.elim_some,← Int.natCast_natAbs]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun t => (a t).natAbs) (Finset.mem_univ j))
  rw [firstIndex,Fin.sum_univ_one]
  calc
    _ ≤ ∑ j, |((i 0).1 j).elim 0 a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (radius a:ℤ) := Finset.sum_le_sum fun j _ => h _
    _ = _ := by simp [mul_comm]

def flagMap (d : ℕ) : Tensor.Inputs r d →ₗ[ℂ] groupPolynomials G d :=
  (polynomialMap G d).comp (rho d 1 B).mulVecLin

def dormant (d : ℕ) (p : ℤ) : Submodule ℂ (groupPolynomials G d) :=
  Submodule.span ℂ ((fun i => flagMap G B d (Pi.single i 1)) '' {i | p ≤ firstIndex a i})

theorem dormant_antitone (d : ℕ) : Antitone (dormant G a B d) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono fun _ h' => h.trans h')

theorem dormant_high {p : ℤ} (h : (radius a*d:ℕ) < p) : dormant G a B d p = ⊥ := by
  apply bot_unique
  rw [dormant,Submodule.span_le]
  rintro _ ⟨i,hi,_⟩
  exact False.elim (h.not_ge (hi.trans (abs_le.mp (abs_firstIndex_le a i)).2))

theorem dormant_low (hB : B.det ≠ 0) {p : ℤ} (hp : p ≤ -((radius a*d:ℕ):ℤ)) :
    dormant G a B d p = ⊤ := by
  let T := dormant G a B d p
  have hs (i : Word r d 1) : flagMap G B d (Pi.single i 1) ∈ T :=
    Submodule.subset_span ⟨i,hp.trans (abs_le.mp (abs_firstIndex_le a i)).1,rfl⟩
  have h (v : Tensor.Inputs r d) : flagMap G B d v ∈ T := by
    rw [← (Pi.basisFun ℂ _).sum_repr v,map_sum]
    refine T.sum_mem fun i _ => ?_
    rw [map_smul]
    exact T.smul_mem _ (by simpa using hs i)
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := polynomialMap_surjective G d v
  have hx := h ((rho d 1 B⁻¹).mulVec x)
  change polynomialMap G d ((rho d 1 B).mulVec _) ∈ T at hx
  rwa [Matrix.mulVec_mulVec,← rho_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    rho_one,Matrix.one_mulVec] at hx

end
end ZilberPink.Coordinates.Jets
