import ZilberPink.PeriodClassDense
import ZilberPink.PeriodClassModel

/-!
# Represented periods contain an open subset in full rank
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open ProjectiveModel
variable {z : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel A.smooth z Γ)

include hl in
theorem open_represented {Y : Subvariety A.X} (hp : V.data.p (whole A.X) ≤ V.data.p Y)
    {U : Set A.X} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ O : Set A.X, IsOpen O ∧ ((Y : Set A.X) ∩ O).Nonempty ∧
      (Y : Set A.X) ∩ O ⊆ V.represented hg U := by
  letI := A.irreducible_openPart ho hn
  let B := A.openPart ho
  let p := (A.M.sameCoordinates_restrictOpen ho).regular
  let f := p.comp (B.M.regular_fst A.M)
  let g := B.M.regular_snd A.M
  let R := {t : B.M.Product A.M | t.snd ∈ (Y : Set A.X) ∧
    V.chosenPeriodMap hg t.fst.val = V.chosenPeriodMap hg t.snd}
  have hc : IsClosed R := (Y.isClosed.preimage g.continuous).inter
    (PeriodSymmetry.isClosed_coincident f g (B.M.smooth_segre A.M B.smooth A.smooth) V A.smooth hg hl)
  have he : Product.snd '' R = (Y : Set A.X) ∩ V.represented hg U := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu.1,u.fst.val,u.fst.property,hu.2⟩
    rintro ⟨ht,v,hv,he⟩
    exact ⟨⟨⟨v,hv⟩,t⟩,⟨ht,he⟩,rfl⟩
  have hd : closure (Product.snd '' R) = (Y : Set A.X) := by
    rw [he,V.dense_represented A.smooth hg hp ho hn]
  obtain ⟨O,hO,hN,hI⟩ := exists_open_in_snd_image hc (hd.symm ▸ Y.isIrreducible)
  rw [hd] at hN hI
  rw [he] at hI
  exact ⟨O,hO,hN,hI.trans inter_subset_right⟩

end Variation
end
end ZilberPink.Coordinates
