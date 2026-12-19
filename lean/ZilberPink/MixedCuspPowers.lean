import ZilberPink.MixedCuspCut
import ZilberPink.FaceGrowthFunctor

/-! # Deligne projections preserve the weight filtration of a nilpotent morphism -/

namespace ZilberPink.MixedFiltrations

open Coordinates Matrix WeightEstimate Set

variable {r : ℕ} {N : Mat r} {D : MixedFiltrations ℂ (Vec r)} {d e : ℤ}
    (h : Morphism D D N.mulVecLin d e)

private theorem shift_power (F : ℤ → Submodule ℂ (Vec r)) (t : ℤ)
    (ht : ∀ j, MapsTo N.mulVec (F j) (F (j+t))) (n : ℕ) (j : ℤ) :
    MapsTo (N^n).mulVec (F j) (F (j+n*t)) := by
  intro x hx
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,show j+(↑(n+1):ℤ)*t = (j+n*t)+t by push_cast;ring]
    exact ht _ ih

include h

theorem Morphism.power (n : ℕ) : Morphism D D (N^n).mulVecLin (n*d) (n*e) := by
  refine ⟨shift_power D.W d h.weight n,shift_power D.F e h.hodge n,fun q => ?_⟩
  rw [show q+(n:ℤ)*d-n*e = q+n*(d-e) by ring]
  exact shift_power D.G (d-e) (fun j => by rw [← add_sub_assoc];exact h.opposite j) n q

theorem Morphism.cut_killed (A : Set (ℤ × ℤ)) (n : ℕ) {x : Vec r} (hx : (N^n).mulVec x = 0) :
    (N^n).mulVec (D.cut A x) = 0 := by
  let S := {i : ℤ × ℤ | (i.1-n*d,i.2-n*e) ∈ A}
  have he := (h.power n).cut (U := A) (S := S) fun _ _ => by simp [S]
  have ha : (N^n).mulVec (D.cut A x) = D.cut S ((N^n).mulVec x) := DFunLike.congr_fun he x
  rw [ha,hx,map_zero]

theorem Morphism.cut_power (A : Set (ℤ × ℤ)) (n : ℕ) (x : Vec r) :
    D.cut A ((N^n).mulVec x) = (N^n).mulVec (D.cut {i | (i.1+n*d,i.2+n*e) ∈ A} x) :=
  (DFunLike.congr_fun ((h.power n).cut (U := {i | (i.1+n*d,i.2+n*e) ∈ A}) (S := A) (fun _ _ => Iff.rfl)) x).symm

theorem Morphism.cut_level (A : Set (ℤ × ℤ)) (E : Chains N) (j : ℤ) :
    MapsTo (D.cut A) (E.level j) (E.level j) := by
  intro x hx
  rw [← E.B.sum_repr x,map_sum]
  refine (E.level j).sum_mem fun s _ => ?_
  by_cases hs : E.grade s ≤ j
  · rw [map_smul,E.basis_eq,h.cut_power]
    apply (E.level j).smul_mem
    apply E.level_mono hs
    exact E.level_pow s.2.val (E.level_of_killed (h.cut_killed _ _ (E.nil s.1)))
  rw [← Module.Basis.coord_apply,(E.mem_level _ _).mp hx _ (lt_of_not_ge hs),zero_smul,map_zero]
  exact (E.level j).zero_mem

end ZilberPink.MixedFiltrations
