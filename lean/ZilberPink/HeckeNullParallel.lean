import ZilberPink.HeckeNullContinue

/-!
# Projective uniqueness of a fractional linear transformation
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter
open scoped Topology
noncomputable section
variable {M N : Quad} {u v w : ℂ}

def mul (M N : Quad) : Quad :=
  ![M 0*N 0+M 1*N 2, M 0*N 1+M 1*N 3, M 2*N 0+M 3*N 2, M 2*N 1+M 3*N 3]

theorem det_mul (M N : Quad) : det (mul M N) = det M * det N := by simp [det,mul];ring

theorem det_scale (M : Quad) (c : ℂ) : det (c • M) = c^2 * det M := by simp [det];ring

theorem Relates.mul (h : Relates M v w) (k : Relates N u v) : Relates (mul M N) u w := by
  unfold Relates denom at *
  simp [HeckeNull.mul]
  linear_combination (N 2*u+N 3)*h - (w*M 2-M 0)*k

theorem Relates.scale (h : Relates M u v) (a : ℂ) : Relates (a • M) u v := by
  unfold Relates denom at *
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a*h

theorem Relates.ne (h : Relates M u v) (hd : det M ≠ 0) {u' v' : ℂ} (k : Relates M u' v') (hn : u ≠ u') : v ≠ v' :=
  fun he => hn ((h.reverse.eq_eval ((det_reverse _).symm ▸ hd)).trans
    ((congrArg (eval (HeckeNull.reverse M)) he).trans (k.reverse.eq_eval ((det_reverse _).symm ▸ hd)).symm))

theorem rational.reverse (h : rational M) : rational (reverse M) := by
  have hk (i) : ∃ q : ℚ, (q:ℂ) = - M i := by obtain ⟨q,hq⟩ := h i;exact ⟨-q,by simp [hq]⟩
  intro i
  fin_cases i
  · exact h 3
  · exact hk 1
  · exact hk 2
  · exact h 0

theorem rational_param {P : HeckeDrive.Param} (h : HeckeDrive.Rational P) : rational (param P) := by
  obtain ⟨a,b,c,rfl⟩ := h
  intro i
  fin_cases i
  · exact ⟨a+b*c,by simp [param]⟩
  · exact ⟨b,by simp [param]⟩
  · exact ⟨c,by simp [param]⟩
  · exact ⟨1,by simp [param]⟩

private theorem scalar (hd : Distinct u v w) (h : Relates M u u) (k : Relates M v v) (l : Relates M w w) :
    M 1 = 0 ∧ M 2 = 0 ∧ M 3 = M 0 := by
  unfold Relates denom at *
  have hh {a b : ℂ} (h : a*(M 2*a+M 3) = M 0*a+M 1) (k : b*(M 2*b+M 3) = M 0*b+M 1) (hn : a ≠ b) :
      M 2*(a+b)+M 3-M 0 = 0 := by
    have he : (a-b)*(M 2*(a+b)+M 3-M 0) = 0 := by linear_combination h-k
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  have hn := hh h k hd.1
  have ht := hh h l hd.2.1
  have hj : M 2*(v-w) = 0 := by linear_combination hn-ht
  have he := (mul_eq_zero.mp hj).resolve_right (sub_ne_zero.mpr hd.2.2)
  have hf : M 3 = M 0 := by linear_combination hn - (u+v)*he
  exact ⟨by linear_combination -h + u^2*he + u*hf,he,hf⟩

def Parallel (M N : Quad) : Prop := ∃ c : ℂ, M = c • N

theorem parallel_of_fixed (hn : det N ≠ 0) (hd : Distinct u v w)
    (h : Relates (mul (reverse N) M) u u) (k : Relates (mul (reverse N) M) v v)
    (l : Relates (mul (reverse N) M) w w) : Parallel M N := by
  let B := mul (reverse N) M
  obtain ⟨h₁,h₂,h₃⟩ := scalar hd h k l
  have hi : mul N B = det N • M := by
    ext i
    fin_cases i <;> simp [mul,B,reverse,det] <;> ring
  have hs : mul N B = B 0 • N := by
    change B 1 = 0 at h₁
    change B 2 = 0 at h₂
    change B 3 = B 0 at h₃
    ext i
    fin_cases i <;> simp [mul,h₁,h₂,h₃,mul_comm]
  refine ⟨(det N)⁻¹ * B 0,?_⟩
  rw [mul_smul,←hs,hi,inv_smul_smul₀ hn]

theorem Parallel.relates (h : Parallel M N) (k : Relates N u v) : Relates M u v := by
  obtain ⟨c,rfl⟩ := h
  exact k.scale c

theorem Parallel.minor (h : Parallel M N) (i j : Fin 4) : M i * N j = M j * N i := by
  obtain ⟨c,rfl⟩ := h
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end
end ZilberPink.Legendre.HeckeNull
