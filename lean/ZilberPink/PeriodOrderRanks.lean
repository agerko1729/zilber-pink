import ZilberPink.PeriodOrderFibers
import ZilberPink.PeriodFiberRanks
import ZilberPink.SmoothRanks

/-!
# Period dimension is determined by the subvarieties of period dimension zero
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open Module

variable {s : ℕ} {W : Variation M s}

theorem ContractsWith.period_le (h : V.ContractsWith W) (hs : M.Smooth) (Y : Subvariety X) :
    V.data.p Y ≤ W.data.p Y := by
  obtain ⟨x,hx,_,_,_,⟨A⟩,hm⟩ := V.exists_joint_ranks hs (Y := Y) isClosed_empty
    (fun h' => Y.isIrreducible.1.ne_empty (subset_empty_iff.mp h'))
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  obtain ⟨F,hF,he⟩ := V.exists_flag_coordinates_iff L (V.covers x)
  obtain ⟨G,hG,hg⟩ := W.exists_flag_coordinates_iff L (W.covers x)
  have hi : M.Near x (fun u => u ∈ (Y : Set X) → G u = G x → F u = F x) :=
    (he.and (hg.and (h.fibers hs x))).mono fun _ h' _ hu => h'.1.1.mpr (h'.2.2 (h'.2.1.1.mp hu))
  obtain ⟨y,B,⟨hy,hg'⟩,hr⟩ := A.exists_rank_of_fiber_subset hs hF hG hi ((W.openPatch x x (W.covers x)).and hg)
  obtain ⟨C,hc⟩ := V.transversality x _ A.g A.plot
    (A.plot.eventually_of_near (A.center.symm ▸ V.openPatch x x (V.covers x)))
  have hb := B.center.symm ▸ hy
  obtain ⟨D,hd⟩ := W.transversality x _ B.g B.plot (B.plot.eventually_of_near (W.openPatch _ _ hb))
  rw [he.self.2 _ _ _ A.center A.plot hc,hg'.2 _ _ _ B.center B.plot hd] at hr
  rw [← hm _ A.toLocalPlot x (V.covers x) C hc]
  exact (Int.ofNat_le.mpr hr).trans (W.flagRank_le_period B.plot B.lands hb hd)

theorem period_eq_iff_same_contractions (hs : M.Smooth) :
    V.data.p = W.data.p ↔ ∀ Y, V.data.p Y = 0 ↔ W.data.p Y = 0 := by
  refine ⟨fun he Y => by rw [he],fun h => ?_⟩
  have h₁ : V.ContractsWith W := fun Y => (h Y).mpr
  have h₂ : W.ContractsWith V := fun Y => (h Y).mp
  exact funext fun Y => le_antisymm (h₁.period_le hs Y) (h₂.period_le hs Y)
end
end ZilberPink.Coordinates.Variation
