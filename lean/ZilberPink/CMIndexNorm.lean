import ZilberPink.CMIndexScalar

/-!
# Nonscalar returns and the norm form for a principal lattice
-/

namespace ZilberPink.Legendre.CM

open MatrixGroups
noncomputable section

variable {z : ℂ} {k N : ℕ} {p : ℤ}

private theorem linear_eq {a b : ℤ} (hz : 0 < z.im) (he : (a:ℂ)*z+b = 0) : a=0 ∧ b=0 := by
  have ht := congrArg Complex.im he
  have h : (a:ℝ)*z.im=0 := by simpa [Complex.mul_im] using ht
  have ha : a = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz.ne')
  exact ⟨ha,by simpa [ha] using he⟩

theorem Returns.norm {z : ℂ} (h : Returns N z) (hN : 0 < N) (hz : 0 < z.im) (he : z^2=p*z-k) :
    ∃ d e : ℤ, e ≠ 0 ∧ d^2 + p*d*e + k*e^2 = N := by
  obtain ⟨A,hA,ha,hb⟩ := (returns_iff hN hz).mp h
  let d := A 1 1
  let e := A 1 0
  have ht := (div_eq_iff (row_ne (hA.symm ▸ Nat.cast_pos.mpr hN) hz)).mp hb
  have hl : (↑(A 0 0 - d - p*e):ℂ)*z + ↑(A 0 1 + (k:ℤ)*e) = 0 := by
    unfold d e
    unfold row at ht
    push_cast
    linear_combination ht+(A 1 0:ℂ)*he
  obtain ⟨hh,hh'⟩ := linear_eq hz hl
  have h₀ : A 0 0 = d + p*e := by linarith only [hh]
  have h₁ : A 0 1 = -(k:ℤ)*e := by linarith only [hh']
  refine ⟨d,e,?_,?_⟩
  · intro hv
    apply ha
    refine ⟨d,1,?_⟩
    rw [hv] at h₀ h₁
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,h₀,h₁,show A 1 0=0 from hv,d]
  rw [Matrix.det_fin_two,h₀,h₁] at hA
  change (d+p*e)*d - -(k:ℤ)*e*e=N at hA
  linear_combination hA

theorem returns_of_norm (hz : 0 < z.im) (he : z^2=p*z-k) (hN : 1 < N)
    (d : ℤ) (hd : d^2+p*d+k=N) : Returns N z := by
  let A : MatZ := !![d+p,-(k:ℤ);1,d]
  have ha : A.det = N := by
    simp [A,Matrix.det_fin_two]
    linear_combination hd
  have hp : 1 < A.det := by rw [ha]; exact_mod_cast hN
  apply (returns_iff (by omega) hz).mpr
  refine ⟨A,ha,not_scalarOrbit hp rfl,?_⟩
  apply (div_eq_iff (row_ne (by linarith only [hp]) hz)).mpr
  simp [A,row]
  linear_combination -he

end
end ZilberPink.Legendre.CM
