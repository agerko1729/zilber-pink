import ZilberPink.ThermalChain
import Mathlib.Data.Fin.Tuple.Basic

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

namespace Box

abbrev Cell (k n : ℕ) := Fin (k+1) → Fin (n+1)
abbrev Edge (k n : ℕ) := Fin (k+1) × Fin n × (Fin k → Fin (n+1))
def missed (k n : ℕ) := (k+1)*(n+1)^k

variable {k n : ℕ}

def port (j : Fin n → Fin (n+1)) (e : Edge k n) : Fin (k+1) × Cell k n :=
  (e.1,e.1.insertNth (j e.2.1) e.2.2)

theorem port_injective {j : Fin n → Fin (n+1)} (hj : Injective j) :
    Injective (port (k := k) j) := by
  rintro ⟨a,i,t⟩ ⟨b,l,u⟩ he
  have hab : a = b := congrArg Prod.fst he
  subst b
  have hv := congrArg Prod.snd he
  simp only [port,Fin.insertNth_inj] at hv
  obtain ⟨h₁,h₂⟩ := hv
  cases hj h₁
  cases h₂
  rfl

def position (l r : Fin (k+1) → ℂ) (g : ℝ) (x : Cell k n) :=
  ∑ i, ((x i).val:ℂ) * (r i + g - l i)

/-- The right port of the first cell and the left port of the next
are matched. Each port is used at most once. -/
theorem matching (l r : Fin (k+1) → ℂ) (g : ℝ) :
    Injective (port (k := k) (n := n) Fin.castSucc) ∧ Injective (port (k := k) (n := n) Fin.succ) ∧
      ∀ e : Edge k n, position l r g (port Fin.succ e).2 + l e.1 =
        position l r g (port Fin.castSucc e).2 + r e.1 + g := by
  refine ⟨port_injective (Fin.castSucc_injective _),port_injective (Fin.succ_injective _),?_⟩
  rintro ⟨a,i,t⟩
  have he (b : Fin (n+1)) : position l r g (a.insertNth b t) = (b.val:ℂ) * (r a + g - l a) +
      ∑ j, ((t j).val:ℂ) * (r (a.succAbove j) + g - l (a.succAbove j)) := by
    unfold position
    rw [Fin.sum_univ_succAbove _ a]
    simp
  simp only [port,he,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem counts (k n : ℕ) :
    Fintype.card (Cell k n) = (n+1)^(k+1) ∧
    Fintype.card (Edge k n) = (k+1)*n*(n+1)^k ∧
    Fintype.card (Edge k n) + missed k n = (k+1)*Fintype.card (Cell k n) := by
  simp only [Cell,Edge,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,missed,pow_succ]
  constructor
  · trivial
  constructor <;> ring

def copies (k n : ℕ) := (n+1)*Fintype.card (Cell k n)

theorem ratios (k n : ℕ) :
    (Fintype.card (Edge k n):ℝ) / copies k n = (((k:ℝ)+1)/(n+1)) * (1 - 1/(n+1)) ∧
    (missed k n:ℝ) / copies k n = (((k:ℝ)+1)/(n+1)) * (1/(n+1)) := by
  obtain ⟨ha,hb,_⟩ := counts k n
  unfold copies missed
  rw [ha,hb,pow_succ]
  push_cast
  constructor <;> field_simp
  ring

theorem limits (k : ℕ → ℕ) {L : ℝ}
    (h : Tendsto (fun n : ℕ => ((k n:ℝ)+1)/(n+1)) atTop (𝓝 L)) :
    Tendsto (fun n => (Fintype.card (Edge (k n) n):ℝ) / copies (k n) n) atTop (𝓝 L) ∧
    Tendsto (fun n => (missed (k n) n:ℝ) / copies (k n) n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · simp_rw [(ratios _ _).1]
    simpa only [sub_zero,mul_one] using h.mul (ht.const_sub 1)
  · simp_rw [(ratios _ _).2]
    simpa only [mul_zero] using h.mul ht

/-- Tensor powers of size n+1 in each cell. Padding both sides by a
dummy bit if necessary makes the bit count k(n)+1 positive. -/
theorem measured {g τ L A W : ℝ} (k : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => ((k n:ℝ)+1)/(n+1)) atTop (𝓝 (L/Real.log 2)))
    (B : ∀ n, BitChain g τ (Fintype.card (Edge (k n) n)))
    (hb : ∀ n, (B n).arch 0 + (B n).dyadic 0 + (B n).rest 0 ≤ copies (k n) n * A)
    (hw : ∀ n, copies (k n) n * W ≤ (B n).undo (Fintype.card (Edge (k n) n)) +
      2*missed (k n) n*g*Real.log 2) : Nonempty (Boxes g τ L A W) :=
  ⟨{ copies := fun n => copies (k n) n
     pos := fun n => by unfold copies;rw [(counts _ _).1];positivity
     matched := fun n => Fintype.card (Edge (k n) n)
     missed := fun n => missed (k n) n
     match_limit := (limits k h).1
     miss_limit := (limits k h).2
     chain := B
     initial := hb
     transport := hw }⟩

end Box
end
end ZilberPink.Thermal
