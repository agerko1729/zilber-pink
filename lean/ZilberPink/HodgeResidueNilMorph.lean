import ZilberPink.HodgeResidueExponential

/-! Intertwining unipotent monodromy implies intertwining its polynomial flow. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix NormedSpace LogPolynomial

variable {d r : ℕ} {T : Mat d} {U : Mat r} {A : Matrix (Fin d) (Fin r) ℂ}

private theorem poly_of_nat {f g : ℂ → ℂ}
    (hf : Form (fun _ z => f z)) (hg : Form (fun _ z => g z))
    (he : ∀ n : ℕ, f n = g n) (z : ℂ) : f z = g z := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  let e := (Pi.evalRingHom (fun _ : ℂ => ℂ) 0).comp coefficients.subtype
  have h (u : ℂ) : (p.map e - q.map e).eval u = f u - g u := by
    rw [Polynomial.eval_sub,Polynomial.eval_map,Polynomial.eval_map]
    exact congrArg₂ (· - ·) (hp 0 u) (hq 0 u)
  have h₀ : p.map e - q.map e = 0 := by
    by_contra hn
    apply Set.infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n:ℂ)))
    apply (Polynomial.finite_setOf_isRoot hn).subset
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_setOf_eq,Polynomial.IsRoot,h,he,sub_self]
  exact sub_eq_zero.mp ((h z).symm.trans (by rw [h₀,Polynomial.eval_zero]))

theorem intertwine_pow (h : T * A = A * U) (n : ℕ) : T^n * A = A * U^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem intertwine_nilphase (ht : IsNilpotent T) (hu : IsNilpotent U)
    (h : exp T * A = A * exp U) (z : ℂ) : phase T z * A = A * phase U z := by
  ext i j
  refine poly_of_nat (f := fun t => (phase T t * A) i j) (g := fun t => (A * phase U t) i j) ?_ ?_ ?_ z
  · exact Form.sum Finset.univ fun k => (Frame.exp_nilpotent ht i k).mul (Form.const (A k j))
  · exact Form.sum Finset.univ fun k => (Form.const (A i k)).mul (Frame.exp_nilpotent hu k j)
  intro n
  simpa only [phase,Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul] using
    congrArg (fun M : Matrix (Fin d) (Fin r) ℂ => M i j) (intertwine_pow h n)

private theorem nil_scaled {M : Mat d} (hM : IsNilpotent M) (a : ℂ) : IsNilpotent (a • M) := by
  obtain ⟨n,hn⟩ := hM
  exact ⟨n,by rw [smul_pow,hn,smul_zero]⟩

variable (D : Data T) (E : Data U)

theorem Data.intertwine_N (h : T * A = A * U) (z : ℂ) :
    phase D.N (z / D.m) * A = A * phase E.N (z / E.m) := by
  have he : exp ((E.m:ℂ) • D.N) * A = A * exp ((D.m:ℂ) • E.N) := by
    simp only [Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul,D.pow_exp,E.pow_exp,← pow_mul]
    rw [mul_comm E.m D.m]
    exact intertwine_pow h _
  have hp := intertwine_nilphase (nil_scaled D.nilp _) (nil_scaled E.nilp _) he (z / ((D.m:ℂ)*E.m))
  rw [phase_smul,phase_smul,show z / ((D.m:ℂ)*E.m) * E.m = z / D.m by field_simp [D.m_ne,E.m_ne],
    show z / ((D.m:ℂ)*E.m) * D.m = z / E.m by field_simp [D.m_ne,E.m_ne]] at hp
  exact hp

theorem Data.intertwine_S (h : T * A = A * U) : D.S * A = A * E.S := by
  have he := D.intertwine_N E h (-1)
  rw [neg_div,one_div,neg_div,one_div] at he
  rw [Data.S,Data.S,Matrix.mul_assoc,he,← Matrix.mul_assoc,h,Matrix.mul_assoc]

end ZilberPink.Coordinates.HodgeMinors.Residue
