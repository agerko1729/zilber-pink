import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Two decreasing filtrations opposed on the weight graded pieces

The second decreasing filtration can absorb a shift of the central
weight. In the complex application it is the conjugate Hodge
filtration shifted by that weight.
-/

namespace ZilberPink

structure MixedFiltrations (K E : Type*) [Field K] [AddCommGroup E] [Module K E] where
  W : ℤ → Submodule K E
  F : ℤ → Submodule K E
  G : ℤ → Submodule K E
  inc : Monotone W
  decF : Antitone F
  decG : Antitone G
  low : ∃ j, W j = ⊥
  high : ∃ j, W j = ⊤
  first : ∃ p, F p = ⊤
  last : ∃ p, F p = ⊥
  covers : ∀ j p, W j ≤ W j ⊓ F p ⊔ W j ⊓ G (j-p+1) ⊔ W (j-1)
  opposed : ∀ j p, W j ⊓ F p ⊓ (W j ⊓ G (j-p+1) ⊔ W (j-1)) ≤ W (j-1)

namespace MixedFiltrations

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (D : MixedFiltrations K E)

def front (j p : ℤ) := D.W j ⊓ D.F p

def back (j p : ℤ) := D.W j ⊓ D.G (j-p+1)

def tail (j p : ℤ) := ⨆ i ≤ j, D.back i p

/-- Deligne's summand of first index p and total centered weight j. -/
def piece (j p : ℤ) := D.front j p ⊓ (D.back j (p+1) ⊔ D.tail (j-1) p)

theorem tail_le (j p : ℤ) : D.tail j p ≤ D.W j :=
  iSup₂_le fun _ hi => inf_le_left.trans (D.inc hi)

theorem back_le {i j : ℤ} (h : i ≤ j) (p : ℤ) : D.back i p ≤ D.tail j p :=
  le_iSup₂ (f := fun a (_ : a ≤ j) => D.back a p) i h

theorem tail_mono {i j : ℤ} (h : i ≤ j) (p : ℤ) : D.tail i p ≤ D.tail j p :=
  iSup₂_le fun _ hi => D.back_le (hi.trans h) p

theorem tail_eq (j p : ℤ) : D.tail j p = D.back j p ⊔ D.tail (j-1) p := by
  refine le_antisymm (iSup₂_le fun i hi => ?_) (sup_le (D.back_le le_rfl _) (D.tail_mono (by omega) _))
  rcases hi.eq_or_lt with rfl | h
  · exact le_sup_left
  exact (D.back_le (by omega) p).trans le_sup_right

theorem tail_prev {j p : ℤ} {x : E} (hx : x ∈ D.tail j p) (hw : x ∈ D.W (j-1)) : x ∈ D.tail (j-1) p := by
  rw [D.tail_eq] at hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have ha := (D.W (j-1)).sub_mem hw (D.tail_le _ _ hv)
  rw [add_sub_cancel_right] at ha
  exact (D.tail _ _).add_mem (D.back_le le_rfl _ ⟨ha,D.decG (by omega) hu.2⟩) hv

end MixedFiltrations
end ZilberPink
