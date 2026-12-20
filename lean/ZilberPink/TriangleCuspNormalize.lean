import ZilberPink.TriangleCuspPrimitive
import ZilberPink.AndreModularBranch

/-!
# Normalizing a triple of modular functions at a common cusp
-/

namespace ZilberPink.Legendre.TriangleCusp

open CM MatrixGroups Coordinates Set UpperHalfPlane
noncomputable section

structure Sheet where
  n : ℕ
  a : ℤ
  pos : 0 < n
  lo : 0 ≤ a
  hi : a < n

def Sheet.arg (S : Sheet) (z : ℂ) := (z + S.a) / (S.n : ℂ)

theorem Sheet.upper (S : Sheet) {z : ℂ} (h : 0 < z.im) : 0 < (S.arg z).im := by
  unfold arg
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
  simpa using div_pos h (show 0 < (S.n : ℝ) by exact_mod_cast S.pos)

def triple (f g : ℂ → ℂ) (z : ℂ) : Vec 3 := ![Andre.j z,Andre.j (f z),Andre.j (g z)]

def lifts (f g : ℂ → ℂ) : Set (Vec 3) := triple f g '' {z | 0 < z.im}

private theorem clean_top {n : ℕ} (A : Rep n) (g : SL(2,ℤ)) (h : CleanColumn ((g : MatZ) * A.mat)) :
    A.mat 0 0 = 1 := by
  have hp := A.top_pos
  by_contra hn
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show (A.mat 0 0).toNat ≠ 1 by omega)
  have he : (p : ℤ) ∣ A.mat 0 0 := by
    rw [← Int.toNat_of_nonneg hp.le]
    exact_mod_cast hd
  refine h p hp' fun i => ?_
  rw [Matrix.mul_apply,Fin.sum_univ_two,A.low,mul_zero,add_zero]
  exact dvd_mul_of_dvd_right he _

private theorem clean_sheet {A : MatZ} (hA : 0 < A.det) (h : CleanColumn A) :
    ∃ S : Sheet, ∀ z : ℂ, 0 < z.im → Andre.j (frac A z) = Andre.j (S.arg z) := by
  let n := A.det.toNat
  have hn : 0 < n := by unfold n; omega
  obtain ⟨B,g,hg⟩ := Rep.exists_of_det hn A (Int.toNat_of_nonneg hA.le).symm
  have ht := clean_top B g (hg ▸ h)
  have hb : B.mat 1 1 = n := by simpa only [ht,one_mul] using B.diagonal
  let S : Sheet := ⟨n,B.mat 0 1,hn,B.nonneg,hb ▸ B.reduced hn⟩
  have he (z : ℂ) : frac B.mat z = S.arg z := by simp [frac,row,ht,hb,B.low,Sheet.arg,S]
  refine ⟨S,fun z hz => ?_⟩
  unfold Andre.j
  rw [hg,Delta.modular_J.frac_mul g (B.det_pos hn) hz,he]

theorem exists_common_cusp {A B : MatZ} (hA : 0 < A.det) (hB : 0 < B.det) :
    ∃ S T : Sheet, lifts (frac A) (frac B) = lifts S.arg T.arg := by
  obtain ⟨a,ha,pa,ea⟩ := exists_primitive hA
  obtain ⟨b,hb,pb,eb⟩ := exists_primitive hB
  rw [← ea,← eb]
  obtain ⟨g,hg,hg'⟩ := exists_clean_columns pa pb ha hb
  have hd : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  obtain ⟨S,hS⟩ := clean_sheet (by rw [Matrix.det_mul]; exact mul_pos ha hd) hg
  obtain ⟨T,hT⟩ := clean_sheet (by rw [Matrix.det_mul]; exact mul_pos hb hd) hg'
  have he (z : ℍ) : triple (frac a) (frac b) (↑(g • z)) = triple S.arg T.arg z := by
    have h₀ : Andre.j (↑(g • z)) = Andre.j z := by rw [Andre.j,Delta.modular_J.action,Andre.j]
    unfold triple
    rw [h₀,← frac_smul,← CM.frac_mul _ hd z.im_pos,← CM.frac_mul _ hd z.im_pos,hS _ z.im_pos,hT _ z.im_pos]
  refine ⟨S,T,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    let u : ℍ := ⟨z,hz⟩
    refine ⟨↑(g⁻¹ • u),(g⁻¹ • u).im_pos,?_⟩
    rw [← he,smul_inv_smul]
  rintro _ ⟨z,hz,rfl⟩
  let u : ℍ := ⟨z,hz⟩
  exact ⟨↑(g • u),(g • u).im_pos,he u⟩

end
end ZilberPink.Legendre.TriangleCusp
