import ZilberPink.CMSweepTransfer

/-!
# Which special subvarieties can account for a loss?

A loss requires a nonarithmetic special subvariety with the
same orbit rank as the point. Each fixed such special subvariety
accounts for only finitely many isolated point drops on the input,
and must have orbit dimension at least two below the ambient one.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set
noncomputable section
variable {S : ModelObj} {r : ℕ} (hs : S.M.StableOverAlgebraics) (V : Variation S.M r)

def exceptionalSpecials : Set (Subvariety S.X) :=
  {Z ∈ V.data.special | ¬ Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) ∧
    V.data.a Z + 2 ≤ V.data.a (whole S.X)}

theorem special_of_loss {Y : Subvariety S.X} {x : S.X} (hx : x ∈ lostRank hs V Y) :
    ∃ Z ∈ exceptionalSpecials V, x ∈ (Z : Set S.X) ∧ V.data.a Z = V.pointOrbitRank x := by
  obtain ⟨Z,hZ,hXZ,hg⟩ := Data.exists_special (V.data_bounds S.smooth) (point x)
  have he : V.data.a Z = V.pointOrbitRank x :=
    (V.domain_eq_smooth S.smooth hXZ hg.symm).symm.trans (V.domain_point x)
  refine ⟨Z,⟨hZ,?_,?_⟩,hXZ rfl,he⟩
  · intro ha
    have hl := V.domain_mono (hs.envelope_le ha hXZ)
    have hr := V.domain_mono (hs.le_envelope Y)
    have ht := hx.2.2
    omega
  have ht := hx.1.2.1
  have hX : point x < Y := lt_of_le_of_ne (singleton_subset_iff.mpr hx.1.1)
    (fun he => ht.ne (congrArg V.data.e he))
  have hd := sdim_strictMono S.smooth.1 hX
  rw [S.point_dim] at hd
  have hr := V.domain_mono (le_whole Y)
  rw [V.source_defect_point,Variation.source_defect_sdim] at ht
  omega

theorem finite_isolated_rank (Y Z : Subvariety S.X) :
    {x ∈ V.maximalDropsIn Y | x ∈ (Z : Set S.X) ∧ V.data.a Z = V.pointOrbitRank x}.Finite := by
  letI := S.M.noetherian
  have hi : Function.Injective (point : S.X → Subvariety S.X) := by
    intro x y h
    exact (show x ∈ (point y : Set S.X) from h ▸ (show x ∈ (point x : Set S.X) from rfl))
  have hc := Y.isClosed.inter Z.isClosed
  refine ((finite_maximalMembers_inside hc).preimage hi.injOn).subset ?_
  rintro x ⟨hx,hz,he⟩
  obtain ⟨C,hC,hXC⟩ := exists_maximal_inside hc (Z:=point x) (singleton_subset_iff.mpr ⟨hx.1,hz⟩)
  have hy : C ≤ Y := fun _ h => (hC.1 h).1
  have ht := V.domain_mono (show C ≤ Z from fun _ h => (hC.1 h).2)
  have hd : 0 ≤ sdim C := Int.natCast_nonneg _
  have hl := hx.2.1
  rw [V.source_defect_point] at hl
  have hlt : V.data.e C < V.data.e Y := by rw [Variation.source_defect_sdim]; omega
  rwa [hx.2.2 C hy (hXC rfl) hlt] at hC

theorem finite_loss_of_specials (h : (exceptionalSpecials V).Finite) (Y : Subvariety S.X) :
    (lostRank hs V Y).Finite := by
  apply (h.biUnion (fun Z _ => finite_isolated_rank V Y Z)).subset
  intro x hx
  obtain ⟨Z,hZ,hxZ,he⟩ := special_of_loss hs V hx
  exact mem_iUnion₂.mpr ⟨Z,hZ,hx.1,hxZ,he⟩

def LossHeight : Prop :=
  ∀ Y, V.data.p Y = sdim Y → ∃ H, ∀ x ∈ lostRank hs V Y, V.intrinsicHeight (point x) ≤ H

theorem lossHeight_iff : LossHeight hs V ↔ ∀ Y, V.data.p Y = sdim Y → (lostRank hs V Y).Finite := by
  constructor
  · intro h Y hp
    obtain ⟨H,hH⟩ := h Y hp
    exact (V.finite_relative_below Y H).subset (fun x hx => ⟨hx.1,hH x hx⟩)
  intro h Y hp
  obtain ⟨H,hH⟩ := ((h Y hp).image fun x => V.intrinsicHeight (point x)).bddAbove
  exact ⟨H,fun x hx => hH ⟨x,hx,rfl⟩⟩

theorem loss_of_height (h : LossHeight hs V) : GenericLoss hs V := by
  intro Y hp
  rw [((lossHeight_iff hs V).mp h Y hp).isClosed.closure_eq]
  intro hh
  obtain ⟨x,hx,he⟩ := (V.domain_isGreatest Y).1
  have ht := (hh hx).1.2.1
  rw [V.source_defect_point,he,Variation.source_defect_sdim] at ht
  have hd : 0 ≤ sdim Y := Int.natCast_nonneg _
  omega

theorem loss_of_few_specials (h : (exceptionalSpecials V).Finite) : GenericLoss hs V :=
  loss_of_height hs V ((lossHeight_iff hs V).mpr fun Y _ => finite_loss_of_specials hs V h Y)

end
end ZilberPink.Coordinates.CMSweep
