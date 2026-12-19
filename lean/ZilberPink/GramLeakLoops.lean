import ZilberPink.GramLeakShears
import ZilberPink.GramLeakEllipsoid

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix CauchyGate
variable {I : Type} [Fintype I] [DecidableEq I]

def double (X : Frame I) : Frame (I ⊕ I) where
  val := fromBlocks X.val 0 0 X.val
  inv := fromBlocks (X⁻¹).val 0 0 (X⁻¹).val
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

private theorem relative_sub (A B : Matrix I I ℂ) (X : Frame I) :
    relative (A-B) X X = relative A X X - relative B X X := by simp [relative,mul_sub,sub_mul]

private theorem relative_add (A B : Matrix I I ℂ) (X : Frame I) :
    relative (A+B) X X = relative A X X + relative B X X := by simp [relative,mul_add,add_mul]

theorem relative_gate (A B : Matrix I I ℂ) (X : Frame I) :
    relative (gate A B) (double X) (double X) = gate (relative A X X) (relative B X X) := by
  have hb (E F G H : Matrix I I ℂ) :
      relative (fromBlocks E F G H) (double X) (double X) =
        fromBlocks (relative E X X) (relative F X X) (relative G X X) (relative H X X) := by
    change fromBlocks (X⁻¹).val 0 0 (X⁻¹).val * fromBlocks E F G H * fromBlocks X.val 0 0 X.val = _
    simp [fromBlocks_multiply,relative]
  unfold gate
  rw [hb,relative_sub,relative_sub,relative_sub,relative_add,
    relative_mul _ _ X X X,relative_mul _ _ X X X,relative_mul _ _ X X X,relative_one]

theorem leak_gate (A B : Matrix I I ℂ) (X : Frame I) :
    leak (gate A B) (double X) (double X) ≤ 4*slack (I ⊕ I) + 2*leak A X X + leak B X X := by
  unfold leak
  rw [relative_gate]
  exact logVol_gate _ _

variable {S : Type} (a : S → Matrix I I ℂ) (X : ℕ → Frame I)

/-- The list is read from right to left. X 0 is the initial state. -/
def expense : List S → ℝ
  | [] => 0
  | i :: s => leak (a i) (X s.length) (X (s.length+1)) + expense s

theorem leak_product (s : List S) :
    leak (s.map a).prod (X 0) (X s.length) ≤ slack I + expense a X s := by
  induction s with
  | nil => simpa [expense,leak] using (logVol_one (I := I))
  | cons i s ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,expense]
    exact (leak_mul _ _ _ (X s.length) _).trans (by linarith only [ih])

/-- The two words can pass through different states. Only their
initial and final states must agree. -/
theorem leak_loops (Y : ℕ → Frame I) (s t : List S)
    (hs : X s.length = X 0) (ht : Y t.length = X 0) (h₀ : Y 0 = X 0) :
    let U := gate (s.map a).prod (t.map a).prod
    let Z := double (X 0)
    leak U⁻¹ Z Z = leak U Z Z ∧ leak U Z Z ≤ 11*slack I + 2*expense a X s + expense a Y t := by
  refine ⟨leak_inv _ _ (det_gate ..),?_⟩
  have h := leak_gate (s.map a).prod (t.map a).prod (X 0)
  have h₁ := leak_product a X s
  have h₂ := leak_product a Y t
  rw [hs] at h₁
  rw [ht,h₀] at h₂
  rw [show slack (I ⊕ I) = 2*slack I by simp only [slack,Fintype.card_sum,Nat.cast_add];ring] at h
  linarith only [h,h₁,h₂]

end
end ZilberPink.GramLeak
