import ZilberPink.ArithmeticFramePolynomial
import ZilberPink.ArithmeticFrameAverage
import ZilberPink.ArithmeticFrameBlocks

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Matrix
variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {h : M.IsArithmetic}

theorem Good.matrixMul {I J L : Type} [Fintype J] {F : M.Ω → Matrix I J ℂ} {D : M.Ω → Matrix J L ℂ}
    (hf : ∀ i j, Good h (fun x => F x i j)) (hd : ∀ j k, Good h (fun x => D x j k)) (i : I) (k : L) :
    Good h (fun x => (F x * D x) i k) :=
  Good.sum _ fun j => (hf i j).mul (hd j k)

namespace Deck
variable {G : Type} [Group G] [Fintype G] (D : Deck M G) [ConnectedSpace M.Ω]

/-- Every representation with algebraic entries has an arithmetic
equivariant frame invertible on the entire covering space. -/
theorem matrix_frame (h : M.IsArithmetic) (ρ : G →* Mat m)
    (hρ : ∀ g i j, IsAlgebraic ℚ (ρ g i j)) :
    ∃ B : M.Ω → Mat m, (∀ i j, Good h (fun x => B x i j)) ∧
      (∀ x, (B x).det ≠ 0) ∧ ∀ g x, B (D.act g x) = ρ g * B x := by
  classical
  let I := Word G n × Fin m
  let S (x : M.Ω) : Matrix (Fin m) I ℂ := columns (D.average ρ x)
  let V (x : M.Ω) : Matrix I (Fin m) ℂ := rows (D.average (fun g => ρ g⁻¹) x)
  have hs (x) : Surjective (S x).mulVec := by
    obtain ⟨c,hc⟩ := D.average_identity (m := m) x
    exact columns_surjective (hc _ ρ.map_one)
  have hv (x) : Injective (V x).mulVec := by
    obtain ⟨c,hc⟩ := D.average_identity (m := m) x
    exact rows_injective (hc (fun g => ρ g⁻¹) (by simp))
  have hs' (i : Fin m) (j : I) : Good h (fun x => S x i j) := D.average_good h hρ j.1 i j.2
  have hv' (i : I) (j : Fin m) : Good h (fun x => V x i j) :=
    D.average_good h (fun g => hρ g⁻¹) i.1 i.2 j
  have hS (g x) : S (D.act g x) = ρ g * S x :=
    (congrArg columns (funext (D.average_left ρ g x))).trans (left_mul _ _)
  have hV (g x) : V (D.act g x) = V x * ρ g⁻¹ :=
    (congrArg rows (funext (D.average_right ρ g x))).trans (right_mul _ _)
  have hd (i j : I) : ∃ a : Ring, ∀ x, evaluate M x a = (V x * S x) i j := by
    apply (Good.matrixMul hv' hs' i j).descends
    intro x y he
    obtain ⟨g,rfl⟩ := D.transitive x y he
    change _ = (V (D.act g x) * S (D.act g x)) i j
    rw [hS,hV,Matrix.mul_assoc,← Matrix.mul_assoc (ρ g⁻¹),← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
  choose a ha using hd
  let A : Matrix I I Ring := a
  have hA (x) : A.map (evaluate M x) = V x * S x := Matrix.ext fun i j => ha i j x
  obtain ⟨C,hC⟩ := exists_frame (detects M) hs hv A hA
  let B := fun x => S x * C.map (evaluate M x)
  have he (i : I) (j : Fin m) : Good h (fun x => C.map (evaluate M x) i j) := Good.poly h (C i j)
  refine ⟨B,Good.matrixMul hs' he,hC,fun g x => ?_⟩
  have ht : evaluate M (D.act g x) = evaluate M x := congrArg
    (fun w : PathCover.punctured P => Polynomial.eval₂RingHom inc w.val) ((D.arrow g).proj x)
  unfold B
  rw [hS,ht,Matrix.mul_assoc]

end Deck
end
end ZilberPink.ArithmeticFrame
