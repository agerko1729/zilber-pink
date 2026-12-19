import ZilberPink.LegendreConnected

/-!
# Three open charts covering the twice-punctured complex plane
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

inductive Patch
  | middle | left | right
  deriving DecidableEq

namespace Patch

def region : Patch → Set ℂ
  | middle => cut
  | left => {z | z.re < 0 ∨ z.im ≠ 0}
  | right => {z | 1 < z.re ∨ z.im ≠ 0}

def arg : Patch → ℂ → ℂ
  | middle => id
  | left => T
  | right => T ∘ S

theorem isOpen (i : Patch) : IsOpen i.region := by
  have h : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  cases i
  · exact open_cut
  · exact (isOpen_lt Complex.continuous_re continuous_const).union h
  · exact (isOpen_lt continuous_const Complex.continuous_re).union h

theorem nonreal {z : ℂ} (h : z.im ≠ 0) (i : Patch) : z ∈ i.region := by
  cases i
  · exact cut_nonreal h
  · exact .inr h
  · exact .inr h

def pick (z : ℂ) : Patch := if z.re < 0 then left else if 1 < z.re then right else middle

theorem covers {z : ℂ} (ha : z ≠ 0) (hb : z ≠ 1) : z ∈ (pick z).region := by
  by_cases hn : z.im = 0
  swap
  · exact nonreal hn _
  unfold pick
  split_ifs with hl hr
  · exact Or.inl hl
  · exact Or.inl hr
  apply mem_cut.mpr
  left
  exact ⟨lt_of_le_of_ne (le_of_not_gt hl) (fun he => ha (Complex.ext he.symm hn)),
    lt_of_le_of_ne (le_of_not_gt hr) (fun he => hb (Complex.ext he hn))⟩

theorem overlap {i j : Patch} {z : ℂ} (hi : z ∈ i.region) (hj : z ∈ j.region) (h : i ≠ j) : z.im ≠ 0 := by
  intro hn
  cases i <;> cases j <;> simp [region,mem_cut,hn] at hi hj h <;> linarith

end Patch
end
end ZilberPink.Legendre
