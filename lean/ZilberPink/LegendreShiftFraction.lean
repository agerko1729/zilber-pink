import ZilberPink.LegendreDeltaInvariant
import ZilberPink.LegendreExceptions

/-!
# Cancellation at the common poles of the two shifted j-functions
-/

namespace ZilberPink.Legendre

open Polynomial
noncomputable section

theorem jInvariant_partial (x : ℂ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    jInvariant x = 256*(x^2-x+3+(x⁻¹^2-x⁻¹)+((x-1)⁻¹^2+(x-1)⁻¹)) := by
  unfold jInvariant
  field_simp [sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₁.symm]
  ring

theorem shifted_partial {x y : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) (h₂ : y ≠ 0) (h₃ : y ≠ 1)
    (he : y = x-1) :
    jInvariant x - jInvariant y = 256 * (2*(y+y⁻¹) + (x⁻¹^2-x⁻¹) - ((x-2)⁻¹^2+(x-2)⁻¹)) := by
  rw [jInvariant_partial x h₀ h₁,jInvariant_partial y h₂ h₃,show y-1=x-2 by rw [he]; ring,he]
  ring

theorem finite_shifted_equal :
    {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧ z.2 = z.1-1 ∧
      jInvariant z.1 = jInvariant z.2}.Finite := by
  let N (u : Polynomial ℂ) := 256*(1-u+u^2)^3
  let D (u : Polynomial ℂ) := u^2*(1-u)^2
  let p := N X * D (X-1) - N (X-1) * D X
  have hp : p ≠ 0 := by
    intro he
    have hh := congrArg (eval (0:ℂ)) he
    norm_num [p,N,D] at hh
  apply (p.roots.toFinset.finite_toSet.image (fun x : ℂ => (x,x-1))).subset
  rintro ⟨x,y⟩ ⟨hx,hy,he,hj⟩
  change y = x-1 at he
  subst y
  refine ⟨x,?_,rfl⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
  have hd {t : ℂ} (h : t ∈ exceptional) : t^2*(1-t)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ (sub_ne_zero.mpr h.2.1.symm))
  have h := (div_eq_div_iff (hd hx) (hd hy)).mp hj
  simpa [p,N,D,sub_eq_zero] using h

end
end ZilberPink.Legendre
