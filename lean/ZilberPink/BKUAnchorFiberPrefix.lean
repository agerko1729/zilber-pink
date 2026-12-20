import ZilberPink.BKUAnchorFiberFamily

/-!
# A defect bound when all diagonal slices miss a component

In the absence of a slice exhibiting the weak optimum, every
additional slot costs at least one more unit of source defect
than the moving defect of the optimum.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth ProjectiveModel
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {A : Set B.X}

def powerInput (B : ModelObj) (A : Set B.X) (n : ℕ) : Set (origin.power B n).X :=
  (origin.packed B).input (fun _ => A) n

theorem powerInput_succ (n : ℕ) (t : (origin.power B (n+1)).X) :
    t ∈ powerInput B A (n+1) ↔ t.fst ∈ powerInput B A n ∧ t.snd ∈ A :=
  origin.input_succ B (fun _ => A) n t

theorem isClosed_powerInput (hA : IsClosed A) (n : ℕ) : IsClosed (powerInput B A n) :=
  origin.closed_inputs B (fun _ => A) (hA.preimage (origin.M.regular_snd B.M).continuous) n

theorem powerInput_coe (Y : Subvariety B.X) (n : ℕ) :
    powerInput B Y n = (PointExcess.power Y n : Set (origin.power B n).X) :=
  Set.ext fun x => (mem_power_pack Y n x).symm

theorem powerInput_defined (hb : B.M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (n : ℕ) :
    Chow.DefinedOverAlgebraics (origin.power B n).M.chow (powerInput B A n) :=
  origin.input_definedOverAlgebraics B origin_stable hb (fun _ => A)
    (fun σ _ => hb.image_eq_of_definedOverAlgebraics hA σ) n (isClosed_powerInput
      (B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos (Classical.arbitrary B.X)) hA)) n)

variable {Z : Subvariety B.X} {x : B.X}

theorem defect_lower_of_no_slice (hA : IsClosed A) (hZ : Z ∈ optima (movingSource W) (inside A))
    (hx : x ∈ (Z : Set B.X)) (n : ℕ) (T : Subvariety (origin.power B n).X)
    (hT : T ∈ inside (powerInput B A n)) (hz : PointExcess.power Z n ≤ T)
    (hn : ∀ F ∈ relations n T, Z ∉ maximalMembers (inside (F x))) :
    (n : ℤ) * (movingSource W Z + 1) ≤ (origin.joint B W n).V.data.e T := by
  induction n with
  | zero =>
    have hd : sdim T ≤ 0 :=
      ((sdim_strictMono (origin.power B 0).smooth.1).monotone (le_whole T)).trans_eq origin_dimension
    obtain ⟨y, _, he⟩ := ((origin.joint B W 0).V.domain_isGreatest T).1
    have ha : 0 ≤ (origin.joint B W 0).V.data.a T := he ▸ Filtered.rank_nonneg _ _
    change (0 : ℤ) * _ ≤ (origin.joint B W 0).V.data.a T - sdim T
    omega
  | succ n ih =>
    have hT' : truncate T ∈ inside (powerInput B A n) :=
      closure_minimal (image_subset_iff.mpr (fun t ht => ((powerInput_succ n t).mp (hT ht)).1))
        (isClosed_powerInput hA n)
    have hz' : PointExcess.power Z n ≤ truncate T := by
      rw [← truncate_power Z n]
      exact truncate_mono hz
    have h := ih (truncate T) hT' hz' (fun F hF => hn F (mem_insert_of_mem _ hF))
    letI := B.M.noetherian
    have ht : Z ∈ inside (slice T (diagonal B n x)) := fun y hy => hz ⟨mem_power_diagonal hx n, hy⟩
    obtain ⟨C, hc, hle⟩ := exists_maximal_inside (isClosed_slice T _) ht
    have hC : C ∈ inside A := fun y hy =>
      ((powerInput_succ n (Product.mk (diagonal B n x) y)).mp (hT (hc.1 hy))).2
    have hlt : Z < C := lt_of_le_of_ne hle fun he => hn (diagonalSlice T) (mem_insert _ _) (he.symm ▸ hc)
    have hr := hZ.2 C hC hlt
    have hd := slice_movingSource W hc
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

end
end ZilberPink.Coordinates.OwnEnvelope
