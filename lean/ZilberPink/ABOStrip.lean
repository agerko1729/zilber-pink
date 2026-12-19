import ZilberPink.ABOSamples

/-!
# Fixed tests throughout a bounded strip

The choice of a logarithm may change the path marking.
The decay estimate works for every logarithm with bounded
real part, including choices on overlapping strips.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.BoundaryChart

open HalfplaneProduct
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (D : M.BoundaryChart) {x : X}

def IsLift (S : HolomorphicSector M x D.K D.k) : Prop :=
  ∀ (p : D.K) z, z ∈ upper D.k → (S.lift (p,z)).proj = M.point (D.base (p,z))

theorem strip_decay (hM : M.StableOverAlgebraics) {S : HolomorphicSector M x D.K D.k}
    (hS : D.IsLift S) (A : ℝ) :
    ∃ (R : ℝ) (b : ℕ), 0 ≤ R ∧ ∀ (p : D.K) (z : Vec D.k) (y : X),
      (S.lift (p,z)).proj = M.point y → (∀ i, 1 ≤ (z i).im) →
      (∀ i, |(z i).re| ≤ A) → M.SectorDecay b R 1 y z := by
  obtain ⟨R,b,hR,hb⟩ := D.sectorDecay hM
  refine ⟨max A R,b,hR.trans (le_max_right _ _),fun p z y hy hz ha => ?_⟩
  have hu : z ∈ upper D.k := fun i => zero_lt_one.trans_le (hz i)
  have he : D.base (p,z) = y := congrArg M.value ((hS p z hu).symm.trans hy)
  obtain ⟨hj,hf⟩ := D.base_spec (D.subset_U p.property) hu
  rw [he] at hj hf
  obtain ⟨w,hw,hw',hr⟩ := exists_logarithm (disk_small hz) (disk_ne z)
  have hd := hb b le_rfl p w y hw' hr hj (by rwa [hw])
  intro i
  have hi : ‖disk w i‖ = ‖disk z i‖ := congrArg (fun u : Vec D.k => ‖u i‖) hw
  rw [norm_disk,norm_disk] at hi
  have he' : (w i).im = (z i).im := neg_inj.mp (Real.exp_injective hi)
  obtain ⟨_,j,hj,q,hq,hn,hle⟩ := hd i
  rw [he'] at hle
  exact ⟨(ha i).trans (le_max_left _ _),j,hj,q,hq,hn,
    hle.trans (Real.exp_le_exp.mpr (sub_le_sub_right (le_max_right _ _) _))⟩

end
end ZilberPink.Coordinates.ProjectiveModel.BoundaryChart
