import ZilberPink.BoundaryPositivityRanges
import ZilberPink.BoundaryPositivityStratum

/-! In a specialization chart the residue and presented filtration
determine locally constant intersection dimensions whenever their
entries are regular over the algebraic numbers. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Module ArithmeticKernel
open scoped Topology
noncomputable section

variable {n d r : ℕ} {x : Vec n} {C : Specialization.Chart x d} {N B : Vec d → Mat r}

private theorem regular_power (h : Regular C N) (j : ℕ) : Regular C (fun t => (N t)^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (regular_one (C:=C) (J:=Fin r))
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem regular_weight (h : Regular C N) (k : ℤ) : RegularRange C (fun t => weight (N t) k) := by
  unfold weight
  refine RegularRange.iSup fun i => RegularRange.iSup fun j => ?_
  by_cases hk : (i.val:ℤ)-2*j.val ≤ k
  · simp only [iSup_pos hk]
    exact (RegularRange.ker (regular_power h _)).map (regular_power h _)
  simp only [iSup_neg hk]
  exact RegularRange.bot

theorem regular_step (h : Regular C B) (a : Fin r → ℤ) (p : ℤ) :
    RegularRange C (fun t => stepSpace a (B t) p) := by
  let L := Matrix.diagonal (fun i => if p ≤ a i then (1:ℂ) else 0)
  have hL : Regular C (fun _ => L) := by
    intro i j
    simp only [L,Matrix.diagonal_apply]
    split_ifs
    · simpa using (regular_rat (C:=C) 1)
    · simpa using (regular_rat (C:=C) 0)
    · simpa using (regular_rat (C:=C) 0)
  refine ⟨Fin r,inferInstance,_,h.mul hL,Eventually.of_forall fun t => ?_⟩
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨L.mulVec u,fun i hi => ?_,mulVec_mulVec ..⟩
    simp only [L,mulVec_diagonal,if_neg (show ¬ p ≤ a i from hi),zero_mul]
  rintro ⟨u,hu,rfl⟩
  have he : L.mulVec u = u := by
    ext i
    by_cases hh : p ≤ a i
    · simp only [L,mulVec_diagonal,if_pos hh,one_mul]
    simp only [L,mulVec_diagonal,if_neg hh,zero_mul,hu i hh]
  exact ⟨u,by change (B t * L).mulVec u = _; rw [←mulVec_mulVec,he]⟩

theorem intersectionDim_regular (a : Fin r → ℤ) (hN : Regular C N) (hB : Regular C B) (p k : ℤ) :
    ∀ᶠ t in 𝓝 0, intersectionDim a (N t) (B t) p k = intersectionDim a (N 0) (B 0) p k := by
  filter_upwards [(regular_step hB a p).inf_dim (regular_weight hN k)] with t ht
  exact congrArg Int.ofNat ht

theorem stratum_regular (a : Fin r → ℤ) (hN : Regular C N) (hB : Regular C B) :
    ∀ᶠ t in 𝓝 0, Stratum a (N 0) (B 0) (N t) (B t) :=
  eventually_all.mpr fun i => (eventually_all_finset _).mpr fun k _ =>
    (intersectionDim_regular a hN hB (a i) k).mono fun _ h => h.symm

end
end ZilberPink.Coordinates.BoundaryPositivity
