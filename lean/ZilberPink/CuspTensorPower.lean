import ZilberPink.JointCuspScale

/-! # A simultaneous unipotent power of the peripheral transports -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {e : Fin k → RationalChange r}

theorem Pencils.exists_uniform_logs (h : Pencils w a Q H (fun i => (e i).l)) (hi : ∀ i, (e i).integral) :
    ∃ (n : ℕ) (N : Fin k → Mat r), 0 < n ∧ Logs N ∧ (∀ i, exp (N i) = (e i).l ^ n) := by
  obtain ⟨m,N,hm,hn,he,_⟩ := h.exists_logs hi
  let n := ∏ i, m i
  let b := fun i => n / m i
  have hd (i) : m i * b i = n := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  let F := fun i => (b i:ℂ) • N i
  refine ⟨n,F,Finset.prod_pos fun i _ => hm i,⟨fun i => (hn.nilp i).smul _,?_,
    fun i j => ((hn.commute i j).smul_left _).smul_right _⟩,?_⟩
  · intro i σ
    simp only [F,Nat.cast_smul_eq_nsmul ℂ,map_nsmul,hn.rational]
  intro i
  rw [show F i = (b i:ℂ) • N i from rfl,Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul,he,← pow_mul,hd]

end ZilberPink.Coordinates.JointCusp
