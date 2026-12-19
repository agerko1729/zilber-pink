import ZilberPink.CMRepresentatives

/-!
# The modular product of all triangular transforms

The product includes each triple with positive diagonal product
equal to the given determinant and reduced translation. The
factors are indexed by matrix orbits even when their values agree.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

variable {N : ℕ}

def Rep.triple (A : Rep N) : ℕ × ℕ × ℕ :=
  ((A.mat 0 0).toNat,(A.mat 0 1).toNat,(A.mat 1 1).toNat)

theorem Rep.entries (A : Rep N) (hN : 0 < N) :
    (A.triple.1 : ℤ) = A.mat 0 0 ∧ (A.triple.2.1 : ℤ) = A.mat 0 1 ∧ (A.triple.2.2 : ℤ) = A.mat 1 1 :=
  ⟨Int.toNat_of_nonneg A.top_pos.le, Int.toNat_of_nonneg A.nonneg, Int.toNat_of_nonneg (A.bot_pos hN).le⟩

theorem Rep.triple_injective (hN : 0 < N) : Function.Injective (Rep.triple (N := N)) := by
  intro A B h
  have ha := A.entries hN
  have hb := B.entries hN
  rw [h] at ha
  apply Subtype.ext
  apply Subtype.ext
  change A.mat = B.mat
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha.1.symm.trans hb.1
  · exact ha.2.1.symm.trans hb.2.1
  · exact A.low.trans B.low.symm
  · exact ha.2.2.symm.trans hb.2.2

def triangularIndices (N : ℕ) : Finset (ℕ × ℕ × ℕ) := Finset.univ.image (Rep.triple (N := N))

theorem mem_triangularIndices (hN : 0 < N) (x : ℕ × ℕ × ℕ) :
    x ∈ triangularIndices N ↔ x.1 * x.2.2 = N ∧ x.2.1 < x.2.2 := by
  rw [triangularIndices,Finset.mem_image]
  constructor
  · rintro ⟨A,_,rfl⟩
    have he := A.entries hN
    have h₁ := A.diagonal
    have h₂ := A.reduced hN
    rw [← he.1,← he.2.2] at h₁
    rw [← he.2.1,← he.2.2] at h₂
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  rcases x with ⟨a,b,d⟩
  rintro ⟨had,hbd⟩
  change a*d = N at had
  change b < d at hbd
  have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (had.symm ▸ hN.ne'))
  let A : MatZ := !![a,b;0,d]
  have hdet : A.det = N := by simp [A,Matrix.det_fin_two,← Nat.cast_mul,had]
  let B : FixedDetMatrix (Fin 2) ℤ (N : ℤ) := ⟨A,hdet⟩
  have hB : B ∈ FixedDetMatrices.reps (N : ℤ) := by
    simpa [FixedDetMatrices.reps,B,A] using And.intro ha hbd
  refine ⟨⟨B,hB⟩,Finset.mem_univ _,?_⟩
  simp [Rep.triple,Rep.mat,B,A]

def normProduct (j : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ x ∈ triangularIndices N, (j z - j (((x.1 : ℂ)*z + x.2.1)/x.2.2))

theorem normProduct_eq (j : ℂ → ℂ) (hN : 0 < N) (z : ℂ) :
    normProduct j N z = ∏ A : Rep N, (j z - j (frac A.mat z)) := by
  rw [normProduct,triangularIndices,Finset.prod_image (Rep.triple_injective hN).injOn]
  apply Finset.prod_congr rfl
  intro A _
  obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
  simp [frac,row,A.low,← h₁,← h₂,← h₃]

variable {j : ℂ → ℂ}

theorem Modular.normProduct_action (h : Modular j) (hN : 0 < N) (g : SL(2,ℤ)) (z : ℍ) :
    normProduct j N (↑(g • z)) = normProduct j N z := by
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [normProduct_eq j hN,normProduct_eq j hN,
    ← Equiv.prod_comp e (fun A => j z - j (frac A.mat z))]
  apply Finset.prod_congr rfl
  intro A _
  obtain ⟨a,ha⟩ := he A
  rw [h.action,← frac_smul,← CM.frac_mul _ hg z.im_pos,ha,h.frac_mul a ((e A).det_pos hN) z.im_pos]

theorem Modular.normProduct (h : Modular j) (hN : 0 < N) : Modular (normProduct j N) := by
  constructor
  · intro z hz
    rw [show CM.normProduct j N = _ from funext (normProduct_eq j hN)]
    refine Finset.analyticAt_fun_prod _ fun A _ => (h.analytic z hz).sub ?_
    exact (h.analytic _ (frac_pos (A.det_pos hN) hz)).comp (analytic_frac (A.det_pos hN) hz)
  · intro z hz
    have he := h.normProduct_action hN ModularGroup.S ⟨z,hz⟩
    rw [modular_S_smul] at he
    simpa [neg_div] using he
  · intro z hz
    have he := h.normProduct_action hN ModularGroup.T ⟨z,hz⟩
    rw [modular_T_smul] at he
    simpa [add_comm] using he

theorem Modular.normProduct_zero (h : Modular j) (hN : 0 < N) (A : MatZ) (hd : A.det = N)
    (z : ℂ) (hz : 0 < z.im) (he : frac A z = z) : CM.normProduct j N z = 0 := by
  obtain ⟨B,g,hB⟩ := Rep.exists_of_det hN A hd
  rw [normProduct_eq j hN]
  apply Finset.prod_eq_zero (Finset.mem_univ B)
  rw [← h.frac_mul g (B.det_pos hN) hz,← hB,he,sub_self]

theorem Modular.product (h : Modular j) (hN : 0 < N) :
    ∃ t : Finset (ℕ × ℕ × ℕ), (∀ x ∈ t, x.1 * x.2.2 = N) ∧
      let F := fun z => ∏ x ∈ t, (j z - j (((x.1 : ℂ)*z + x.2.1)/x.2.2))
      Modular F ∧ ∀ A : MatZ, A.det = N → ∀ z, 0 < z.im → frac A z = z → F z = 0 :=
  ⟨triangularIndices N,fun x hx => ((mem_triangularIndices hN x).mp hx).1,h.normProduct hN,h.normProduct_zero hN⟩

end
end ZilberPink.Legendre.CM
