import ZilberPink.CMRepresentatives

/-!
# Double cosets of positive determinant

Choose the least positive upper left entry of a double translate. Euclidean
division in either direction shows that this entry divides all entries.
-/

namespace ZilberPink.Legendre.CM.HeckeDegree

open UpperHalfPlane MatrixGroups
noncomputable section

private def Change (A B : MatZ) : Prop :=
  ∃ g h : SL(2,ℤ), (g : MatZ) * A * (h : MatZ) = B

private theorem Change.left {A B : MatZ} (h : Change A B) (g : SL(2,ℤ)) : Change A ((g : MatZ)*B) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨g*x,y,by simp [mul_assoc]⟩

private theorem Change.right {A B : MatZ} (h : Change A B) (g : SL(2,ℤ)) : Change A (B*(g : MatZ)) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨x,y*g,by simp [mul_assoc]⟩

private theorem Change.det {A B : MatZ} (h : Change A B) : B.det = A.det := by
  obtain ⟨x,y,rfl⟩ := h
  simp [Matrix.det_mul,x.property,y.property]

private theorem exists_pivot (A : MatZ) (hd : 0 < A.det) :
    ∃ (B : MatZ) (c : ℤ), Change A B ∧ B 0 0 = c ∧ 0 < c ∧
      ∀ T, Change A T → T 0 0 = c → c ∣ T 1 0 ∧ c ∣ T 0 1 := by
  classical
  let P := fun n : ℕ => ∃ B : MatZ, Change A B ∧ B 0 0 = (n : ℤ) ∧ 0 < n
  have hex : ∃ n, P n := by
    obtain ⟨B,g,he⟩ := Rep.exists_of_det (N:=A.det.toNat) (by omega) A (by omega)
    have ht := B.top_pos
    refine ⟨(B.mat 0 0).toNat,B.mat,⟨g⁻¹,1,?_⟩,by omega,by omega⟩
    rw (occs:=.pos [1]) [he]
    rw [← mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
    simp
  obtain ⟨B,hB,he,hn⟩ := Nat.find_spec hex
  let c : ℤ := Nat.find hex
  have hc : 0 < c := Nat.cast_pos.mpr hn
  have hm {X : MatZ} (hX : Change A X) (hpos : 0 < X 0 0) : c ≤ X 0 0 := by
    have hh := Nat.find_min' hex (show P (X 0 0).toNat from ⟨X,hX,by omega,by omega⟩)
    dsimp [c]
    omega
  have hdiv (v : ℤ) (hv : ∀ s : ℤ, ∃ X : MatZ, Change A X ∧ X 0 0 = v - s*c) : c ∣ v := by
    obtain ⟨X,hX,hx⟩ := hv (v / c)
    have hv₁ := Int.emod_nonneg v hc.ne'
    have hv₂ := Int.emod_lt_of_pos v hc
    have heq : X 0 0 = v % c := by rw [hx,Int.emod_def]; ring
    apply Int.dvd_iff_emod_eq_zero.mpr
    by_contra hne
    have hh := hm hX (by omega)
    omega
  refine ⟨B,c,hB,he,hc,fun T hT ht => ⟨?_,?_⟩⟩
  · apply hdiv
    intro s
    let g : SL(2,ℤ) := ⟨!![-s,1;-1,0],by simp [Matrix.det_fin_two]⟩
    refine ⟨_,hT.left g,?_⟩
    simp [g,Matrix.mul_apply,Fin.sum_univ_two,ht]
    ring
  · apply hdiv
    intro s
    let g : SL(2,ℤ) := ⟨!![-s,-1;1,0],by simp [Matrix.det_fin_two]⟩
    refine ⟨_,hT.right g,?_⟩
    simp [g,Matrix.mul_apply,Fin.sum_univ_two,ht]
    ring

def diagonal (N : ℕ) : MatZ := !![1,0;0,(N:ℤ)]

theorem diagonal_det (N : ℕ) : (diagonal N).det = (N:ℤ) := by simp [diagonal,Matrix.det_fin_two]

theorem integral_normal_form (A : MatZ) (hd : 0 < A.det) :
    ∃ (g h : SL(2,ℤ)) (c : ℤ) (N : ℕ), 0 < c ∧ 0 < N ∧
      (g : MatZ) * A * (h : MatZ) = c • diagonal N := by
  obtain ⟨B,c,hB,hc,hp,hm⟩ := exists_pivot A hd
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hm B hB hc
  let g : SL(2,ℤ) := ⟨!![1,0;-u,1],by simp [Matrix.det_fin_two]⟩
  let h : SL(2,ℤ) := ⟨!![1,-v;0,1],by simp [Matrix.det_fin_two]⟩
  let d := B 1 1 - u*c*v
  let T : MatZ := !![c,0;0,d]
  have ht : (g:MatZ) * B * (h:MatZ) = T := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [T,d,g,h,hc,hu,hv] <;> ring
  have hT : Change A T := ht ▸ (hB.left g).right h
  have hd' : 0 < d := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← hT.det] at hd
    simpa [T,Matrix.det_fin_two] using hd
  let k : SL(2,ℤ) := ⟨!![1,1;0,1],by simp [Matrix.det_fin_two]⟩
  have hdiv : c ∣ d := by
    have hh := (hm _ (hT.left k) (by simp [T,k,Matrix.mul_apply,Fin.sum_univ_two])).2
    simpa [T,k,Matrix.mul_apply,Fin.sum_univ_two] using hh
  obtain ⟨n,hn⟩ := hdiv
  have hn' : 0 < n := pos_of_mul_pos_right (hn ▸ hd') hp.le
  obtain ⟨x,y,he⟩ := hT
  refine ⟨x,y,c,n.toNat,hp,by omega,he.trans ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,diagonal,hn,Int.toNat_of_nonneg hn'.le]

end
end ZilberPink.Legendre.CM.HeckeDegree
