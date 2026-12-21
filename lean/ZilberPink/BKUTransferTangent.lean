import ZilberPink.BKUMatchFlag

/-!
# Eliminating the first velocity on a common summand
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open DiskFlow
variable {U : ℂ → Mat r} {W : ℂ → Mat n} {x y : ℂ} {i : Fin n} {j : Fin r}

open Retract
variable {m : ℕ} {a : Fin r → ℤ} {b : Fin n → ℤ} {e : Fin m → ℤ}
    {X Y F : Rect n r} {J : Rect r n} {D N M : Mat n} {c d : ℂ}

theorem Respects.comp {Z : Rect m n} (hz : Respects b e Z) (hx : Respects a b X) :
    Respects a e (Z*X) := by
  intro k l hkl
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : e k < b q
  · rw [hz k q h,zero_mul]
  rw [hx q l ((le_of_not_gt h).trans_lt hkl),mul_zero]

theorem Respects.parabolic (h : Respects b b M) : M ∈ parabolicSpace b 1 :=
  fun p v hv => respects_iff.mp h p ⟨v,hv,rfl⟩

theorem frame_comp (L : Rect n r) (R : Rect r n) (hu : (U x).det ≠ 0) :
    frame U W x y L * frame W U y x R = W y * (L*R) * (W y)⁻¹ := by
  simp only [frame,Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)]

theorem transfer_tangent (hij : b i < a j) (hX : Respects a b X) (hJ : Respects b a J)
    (hd : X*J = D) (he : D*D = D) (hm : Y*J = M) (hn : (N*X) i j ≠ 0)
    (ht : Respects a b (N*X - c • F)) (hs : Respects a b (Y - d • F)) :
    ∃ k : ℂ, D * (M - k • N) * D ∈ parabolicSpace b 1 ∧ (d = 1 → k ≠ 0) := by
  have hN := ht i j hij
  change (N*X) i j - c * F i j = 0 at hN
  have hc : c ≠ 0 := fun h => hn (by simpa only [h,zero_mul,sub_zero] using hN)
  have hY : Respects a b (Y - (d/c) • (N*X)) := by
    intro k l hkl
    have h₁ := hs k l hkl
    have h₂ := ht k l hkl
    change Y k l - d * F k l = 0 at h₁
    change (N*X) k l - c * F k l = 0 at h₂
    change Y k l - (d/c) * (N*X) k l = 0
    rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₂,←mul_assoc,div_mul_cancel₀ _ hc,sub_self]
  have hD : Respects b b D := hd ▸ hX.comp hJ
  have hh := (hD.comp ((hY.comp hJ).comp hD)).parabolic
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc N X J,hm,hd] at hh
  refine ⟨d/c,?_,fun h => div_ne_zero (by rw [h];exact one_ne_zero) hc⟩
  simpa only [mul_assoc,sub_mul,smul_mul_assoc,he] using hh

theorem supported_nonvertical (hn : D*N*D ∉ parabolicSpace b 1)
    (h : D*(M - c • N)*D ∈ parabolicSpace b 1) (hc : c ≠ 0) :
    D*M*D ∉ parabolicSpace b 1 := by
  intro hm
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc] at h
  have hk := (parabolicSpace b 1).sub_mem hm h
  rw [sub_sub_cancel] at hk
  exact hn ((Submodule.smul_mem_iff _ hc).mp hk)

end
end ZilberPink.CurveMatch
