import ZilberPink.ABIRatio
import ZilberPink.AAZAction

/-!
# Clearing a fixed finite matrix of low rational expressions
-/

namespace ZilberPink.Precision.JetFamily

open Filter Coordinates MvPolynomial Separation

variable {β I J : Type} [Fintype I] [Fintype J] {n : ℕ} {l : Filter ℕ} {u : ℕ → ℕ}
    {a : β → ℕ} {v : β → Vec n}

theorem clear_matrix (hu : Tendsto u l atTop) {A : β → Matrix I J ℂ}
    (hA : ∀ i j, Ratio l u a v (fun b => A b i j)) :
    ∃ (B : ℕ → Matrix I J (JetRing n)) (D : ℕ → JetRing n), LowMatrix l u B ∧ LowHeight l u D ∧
      ∀ b, eval (v b) (D (a b)) ≠ 0 ∧ (B (a b)).map (eval (v b)) = eval (v b) (D (a b)) • A b := by
  classical
  choose p q hp hq he using fun i : I × J => hA i.1 i.2
  let D := fun a => ∏ i, q i a
  let F := fun i a => ∏ j ∈ Finset.univ.erase i, q j a
  let B : ℕ → Matrix I J (JetRing n) := fun a i j => F (i,j) a * p (i,j) a
  have hF (i) : LowHeight l u (F i) := LowHeight.prod _ hq hu
  refine ⟨B,D,lowMatrix_of_entries hu fun i j => (hF (i,j)).mul (hp (i,j)) hu,LowHeight.prod _ hq hu,fun b => ?_⟩
  have hn : eval (v b) (D (a b)) ≠ 0 := by
    unfold D
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (he i b).1
  refine ⟨hn,?_⟩
  ext i j
  have hd : F (i,j) (a b) * q (i,j) (a b) = D (a b) := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  have hh : A b i j * eval (v b) (q (i,j) (a b)) = eval (v b) (p (i,j) (a b)) :=
    (eq_div_iff (he (i,j) b).1).mp (he (i,j) b).2
  change eval (v b) (F (i,j) (a b) * p (i,j) (a b)) = eval (v b) (D (a b)) * A b i j
  rw [← hd,map_mul,map_mul,← hh]
  ring

end ZilberPink.Precision.JetFamily
