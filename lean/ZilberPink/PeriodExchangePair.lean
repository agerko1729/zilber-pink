import ZilberPink.PeriodExchangeMatrix
import ZilberPink.PeriodSymmetryGroup

/-!
# An integral isometry interchanges the polarized summands
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open HodgeSum
variable (e : RationalChange r) {B C : Mat r}

theorem exchange_integral (he : e.integral) : (exchange e).integral := by
  have h : FixedSpan.Integral (exchangeMatrix e) := exchange_entries e (fun z => ∃ t : ℤ, (t:ℂ) = z) ⟨0,by simp⟩ he.1 he.2
  exact ⟨h,h⟩

theorem exchange_isometry (he : e ∈ isometries Q) : exchange e ∈ isometries (block Q Q) := by
  intro u v
  have hi := (isometries Q).inv_mem he
  change ∀ u v, pairing Q (e.v.mulVec u) (e.v.mulVec v) = pairing Q u v at hi
  change ∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v at he
  simp only [exchange,pairing_block,exchange_left,exchange_right,he,hi,add_comm]

theorem fixes_exchange :
    Fixes (Fin.append a a) (block B C) (exchange e) ↔ ∀ p, e.l.mulVec '' step a C p = step a B p := by
  have h₀ (B : Mat r) (p : ℤ) : (0:Vec r) ∈ step a B p := ⟨0,by simp,by simp⟩
  constructor
  · intro h p
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hj := (mem_step B C (Fin.append 0 u) a a p).mpr (by simpa using And.intro (h₀ B p) hu)
      have hk := (h p).subset (mem_image_of_mem _ hj)
      simpa [exchange] using ((mem_step ..).mp hk).1
    intro hv
    have hj := (mem_step B C (Fin.append v 0) a a p).mpr (by simpa using And.intro hv (h₀ C p))
    obtain ⟨u,hu,he⟩ := (h p).symm.subset hj
    exact ⟨right u,((mem_step ..).mp hu).2,by simpa [exchange] using congrArg left he⟩
  intro h p
  let F := step (Fin.append a a) (block B C) p
  have hk : MapsTo (exchangeMatrix e).mulVec F F := by
    intro u hu
    obtain ⟨hl,hr⟩ := (mem_step ..).mp hu
    refine (mem_step ..).mpr ?_
    rw [exchange_left,exchange_right]
    exact ⟨(h p).subset (mem_image_of_mem _ hr),(e.reverse_image (h p)).subset (mem_image_of_mem _ hl)⟩
  refine Subset.antisymm (image_subset_iff.mpr hk) fun v hv => ⟨_,hk hv,?_⟩
  change (exchangeMatrix e).mulVec ((exchangeMatrix e).mulVec v) = v
  rw [mulVec_mulVec,exchange_twice,one_mulVec]
end
end ZilberPink.Coordinates.PeriodSymmetry
