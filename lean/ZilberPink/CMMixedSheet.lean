import ZilberPink.CMFrobSheet
import ZilberPink.CMSheets

/-!
# Kronecker's mixed error on every sheet of prime determinant
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable {p : ℕ}

theorem laurent_triangle (hp : p.Prime) {a d : ℕ} (b : ℕ) (he : a*d=p) :
    Laurent p (fun z => J (triangle a b d z)) := by
  have hn (i : ℕ) : i*i ≠ p := by
    intro hh
    rcases hp.eq_one_or_self_of_dvd i ⟨i,hh.symm⟩ with h | h
    · rw [h] at hh
      exact hp.ne_one hh.symm
    rw [h] at hh
    have ht := hp.two_le
    nlinarith
  obtain ⟨_,_,ht,_,_⟩ := term_triangle hp.pos hn b he
  simpa only [sub_sub_cancel] using (generator hp.pos).leading.laurent.sub ht.laurent hp.pos

def mixedSheet (p : ℕ) (i : ℕ × ℕ × ℕ) (z : ℂ) : ℂ := mixed p (J z) (J (triangle i.1 i.2.1 i.2.2 z))

theorem mixedSheet_laurent (hp : p.Prime) (ho : Odd p) {i : ℕ × ℕ × ℕ} (hi : i ∈ triangularIndices p) :
    Laurent p (fun z => mixedSheet p i z / p) := by
  obtain ⟨a,b,d⟩ := i
  obtain ⟨he,hb⟩ := (mem_triangularIndices hp.pos _).mp hi
  change a*d = p at he
  change b < d at hb
  have hj := (generator hp.pos).leading.laurent
  have ht := laurent_triangle hp b he
  rcases hp.eq_one_or_self_of_dvd a ⟨d,he.symm⟩ with h | h
  · subst a
    rw [one_mul] at he
    subst d
    refine (((hj.pow p).sub ht hp.pos).mul (divide_error hp ho b).neg).congr' (.of_forall fun z => ?_)
    dsimp only [mixedSheet,mixed]
    ring
  subst a
  have hd : d = 1 := mul_left_cancel₀ hp.ne_zero (he.trans (mul_one p).symm)
  subst d
  have hb' : b = 0 := by omega
  subst b
  refine ((scale_error hp ho).mul (hj.sub (ht.pow p) hp.pos)).congr' (.of_forall fun z => ?_)
  simp only [mixedSheet,mixed,triangle,Nat.cast_zero,Nat.cast_one,add_zero,div_one]
  ring

end Delta
end
end ZilberPink.Legendre
