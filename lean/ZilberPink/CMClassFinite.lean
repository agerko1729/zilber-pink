import ZilberPink.CMClassAction

/-!
# Finiteness at a fixed discriminant

Translate to make the middle coefficient at most the leading
coefficient in absolute value. If the last coefficient is
smaller, inversion decreases the positive leading coefficient.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section
variable {z : ℂ} {m : ℕ} {a b c : ℤ}
variable {j : ℂ → ℂ}

private theorem exists_shift (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ b-2*a*k ∧ b-2*a*k ≤ a := by
  let k := (b+a) / (2*a)
  have hp : 0 < 2*a := by omega
  have h₁ := Int.emod_nonneg (b+a) hp.ne'
  have h₂ := Int.emod_lt_of_pos (b+a) hp
  have he : (b+a) % (2*a) = (b+a) - 2*a*k := by rw [Int.emod_def]
  rw [he] at h₁ h₂
  exact ⟨k,by omega,by omega⟩

theorem Modular.reduced_value (h : Modular j) {a b c : ℤ} {z : ℂ} (he : Equation m z a b c) :
    ∃ a' b' : ℤ, 0 < a' ∧ a' ≤ m ∧ |b'| ≤ a' ∧ j z = j (formRoot m a' b') := by
  obtain ⟨k,h₁,h₂⟩ := exists_shift a b he.pos
  let B := b-2*a*k
  let C := a*k^2-b*k+c
  let w := z + (k:ℂ)
  have hw : Equation m w a B C := he.shift k
  have hj : j w = j z := by simpa only [frac_trans] using h.frac (trans k) he.upper
  rcases le_or_gt a C with hle | hlt
  · have hpos := he.pos
    have hb : |B| ≤ a := abs_le.mpr ⟨h₁,h₂⟩
    have hsq : B^2 ≤ a^2 := by
      rw [← sq_abs B]
      exact pow_le_pow_left₀ (abs_nonneg _) hb _
    have ha : a ≤ (m:ℤ) := by
      have hc := mul_le_mul_of_nonneg_left hle hpos.le
      have ha := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hpos.le
      nlinarith only [hc,ha,hsq,hw.discr,hpos]
    exact ⟨a,B,hpos,ha,hb,hj.symm.trans (congrArg j hw.eq_root)⟩
  have hpos := hw.c_pos
  obtain ⟨u,v,hu,hu',hv,hv'⟩ := Modular.reduced_value h hw.swap
  exact ⟨u,v,hu,hu',hv,hj.symm.trans ((h.inv w hw.upper).symm.trans hv')⟩
termination_by a.toNat
decreasing_by omega

theorem Modular.finite_points (h : Modular j) (m : ℕ) : (j '' Points m).Finite := by
  let f := fun t : ℤ × ℤ => j (formRoot m t.1 t.2)
  let S := Set.Icc (0 : ℤ) m ×ˢ Set.Icc (-(m:ℤ)) m
  have hs : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hs.image f).subset ?_
  rintro _ ⟨z,⟨a,b,c,he⟩,rfl⟩
  obtain ⟨u,v,hu,hu',hv,hh⟩ := h.reduced_value he
  exact ⟨(u,v),⟨⟨hu.le,hu'⟩,abs_le.mp (hv.trans hu')⟩,hh.symm⟩

end
end ZilberPink.Legendre.CM
