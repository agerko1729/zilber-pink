import ZilberPink.MTBlock
import ZilberPink.IntegralChange
import ZilberPink.TwistMatrix

/-! # Direct sums and polynomial tensor actions on integral changes of marking -/

namespace ZilberPink.Coordinates.RationalChange

noncomputable section
open HodgeSum Twist
variable {r s : ℕ}

private theorem block_entries (P : ℂ → Prop) (h : P 0) {A : Mat r} {B : Mat s}
    (hA : ∀ i j, P (A i j)) (hB : ∀ i j, P (B i j)) :
    ∀ i j, P (HodgeSum.block A B i j) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr,hA,hB,h]

def blockChange (e : RationalChange r) (f : RationalChange s) : RationalChange (r+s) where
  l := HodgeSum.block e.l f.l
  v := HodgeSum.block e.v f.v
  lv := by rw [block_mul,e.lv,f.lv,block_one]
  vl := by rw [block_mul,e.vl,f.vl,block_one]
  l_rat := block_entries (fun z => ∃ t : ℚ, (t:ℂ) = z) ⟨0,by simp⟩ e.l_rat f.l_rat
  v_rat := block_entries (fun z => ∃ t : ℚ, (t:ℂ) = z) ⟨0,by simp⟩ e.v_rat f.v_rat

theorem blockChange_integral {e : RationalChange r} {f : RationalChange s}
    (he : e.integral) (hf : f.integral) : (blockChange e f).integral :=
  ⟨block_entries (fun z => ∃ t : ℤ, (t:ℂ) = z) ⟨0,by simp⟩ he.1 hf.1,
    block_entries (fun z => ∃ t : ℤ, (t:ℂ) = z) ⟨0,by simp⟩ he.2 hf.2⟩

variable (p q : ℕ) (w : ℤ)

private theorem rep_entries {R : Type} [CommRing R] (φ : R →+* ℂ) {A : Mat r}
    (h : ∀ i j, ∃ t, φ t = A i j) : ∀ i j, ∃ t, φ t = rep p q w A i j := by
  choose B hB using h
  let C : Matrix (Fin r) (Fin r) R := B
  have he : C.map φ = A := Matrix.ext hB
  intro i j
  exact ⟨liftRep p q w C i j,congrArg (fun M => M i j) ((map_liftRep p q w φ C).trans
    (congrArg (rep p q w) he))⟩

def tensorChange (e : RationalChange r) : RationalChange (size r p q w) where
  l := rep p q w e.l
  v := rep p q w e.v
  lv := by rw [← rep_mul,e.lv,rep_one]
  vl := by rw [← rep_mul,e.vl,rep_one]
  l_rat := rep_entries p q w (Rat.castHom ℂ) e.l_rat
  v_rat := rep_entries p q w (Rat.castHom ℂ) e.v_rat

theorem tensorChange_integral {e : RationalChange r} (he : e.integral) :
    (tensorChange p q w e).integral :=
  ⟨rep_entries p q w (Int.castRingHom ℂ) he.1,rep_entries p q w (Int.castRingHom ℂ) he.2⟩

end
end ZilberPink.Coordinates.RationalChange
