import ZilberPink.ChosenQuotient
import Mathlib.Algebra.Module.Lattice
import Mathlib.GroupTheory.Index

/-!
A finite-index subgroup preserving the standard lattice yields a lattice
invariant under the whole group. Its basis gives a single rational change
of coordinates in which every group element and its inverse are integral.
-/

namespace ZilberPink.Coordinates.RationalChange

variable {r : ℕ}

private abbrev RMat (r : ℕ) := Matrix (Fin r) (Fin r) ℚ

private noncomputable def ratMatrix (g : RationalChange r) : RMat r :=
  fun i j => (g.l_rat i j).choose

private theorem map_ratMatrix (g : RationalChange r) :
    (ratMatrix g).map (algebraMap ℚ ℂ) = g.l := by
  ext i j
  exact (g.l_rat i j).choose_spec

private theorem ratMatrix_one : ratMatrix (1 : RationalChange r) = 1 :=
  Matrix.map_injective (algebraMap ℚ ℂ).injective (by simp [map_ratMatrix])

private theorem ratMatrix_mul (g h : RationalChange r) :
    ratMatrix (g * h) = ratMatrix g * ratMatrix h :=
  Matrix.map_injective (algebraMap ℚ ℂ).injective
    (by simp only [Matrix.map_mul, map_ratMatrix, mul_l])

private theorem integral_ratMatrix {g : RationalChange r} (hg : g.integral) (i j : Fin r) :
    ∃ a : ℤ, (a : ℚ) = ratMatrix g i j := by
  obtain ⟨a, ha⟩ := hg.1 i j
  refine ⟨a, (algebraMap ℚ ℂ).injective ?_⟩
  rw [map_intCast, ha]
  exact congrArg (fun T : Mat r => T i j) (map_ratMatrix g).symm

variable (Γ : Subgroup (RationalChange r))

private noncomputable def orbitLattice : Submodule ℤ (Fin r → ℚ) :=
  Submodule.span ℤ (Set.range fun t : Γ × Fin r => (ratMatrix t.1.val).col t.2)

private theorem col_mem (g : Γ) (j : Fin r) : (ratMatrix g.val).col j ∈ orbitLattice Γ :=
  Submodule.subset_span ⟨(g, j), rfl⟩

private theorem orbitLattice_stable (g : Γ) {v : Fin r → ℚ} (hv : v ∈ orbitLattice Γ) :
    (ratMatrix g.val).mulVec v ∈ orbitLattice Γ := by
  have h : orbitLattice Γ ≤ (orbitLattice Γ).comap
      ((ratMatrix g.val).mulVecLin.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t, j⟩, rfl⟩
    change (ratMatrix g.val * ratMatrix t.val).col j ∈ orbitLattice Γ
    rw [← ratMatrix_mul]
    exact col_mem Γ (g * t) j
  exact h hv

private theorem orbitLattice_isLattice {H : Subgroup (RationalChange r)}
    (hH : ∀ h ∈ H, h.integral) (hi : H.relIndex Γ ≠ 0) :
    Submodule.IsLattice ℚ (orbitLattice Γ) := by
  classical
  constructor
  · letI : (H.subgroupOf Γ).FiniteIndex := ⟨hi⟩
    let T := Γ ⧸ H.subgroupOf Γ
    let rep : T → Γ := Quotient.out
    let E := Set.range fun t : T × Fin r => (ratMatrix (rep t.1).val).col t.2
    have he : orbitLattice Γ = Submodule.span ℤ E := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨g, j⟩, rfl⟩
        let q : T := QuotientGroup.mk g
        let t := rep q
        have ht : t⁻¹ * g ∈ H.subgroupOf Γ :=
          QuotientGroup.eq.mp (Quotient.out_eq q)
        choose a ha using fun k => integral_ratMatrix (hH _ ht) k j
        have hprod : ratMatrix g.val = ratMatrix t.val * ratMatrix (t⁻¹ * g).val := by
          rw [← ratMatrix_mul]
          congr 1
          simp
        have heq : (ratMatrix g.val).col j = ∑ k, a k • (ratMatrix t.val).col k := by
          ext i
          rw [hprod]
          simp only [Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply]
          simp only [zsmul_eq_mul, ha, mul_comm]
          rfl
        change (ratMatrix g.val).col j ∈ Submodule.span ℤ E
        rw [heq]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, k), rfl⟩)
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨q, j⟩, rfl⟩
        exact col_mem Γ (rep q) j
    rw [he]
    exact Submodule.fg_span (Set.finite_range _)
  · apply top_unique
    rw [← (Pi.basisFun ℚ (Fin r)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    have he : (Pi.basisFun ℚ (Fin r)) j = (ratMatrix (1 : RationalChange r)).col j := by
      ext i
      simp [ratMatrix_one, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
    rw [he]
    exact col_mem Γ 1 j

private theorem exists_matrix (L : Submodule ℤ (Fin r → ℚ)) [Submodule.IsLattice ℚ L] :
    ∃ D : RMat r, IsUnit D.det ∧ ∀ A : RMat r, (∀ x ∈ L, A.mulVec x ∈ L) →
      ∃ Z : Matrix (Fin r) (Fin r) ℤ, D⁻¹ * A * D = Z.map (Int.castRingHom ℚ) := by
  classical
  have hd : Module.finrank ℤ L = r := by simpa using Submodule.IsLattice.finrank_of_pi ℚ L
  let b := Module.finBasisOfFinrankEq ℤ L hd
  let D : RMat r := fun i j => (b j).val i
  have he : D.col = b.extendOfIsLattice ℚ := by
    funext j
    rw [Module.Basis.extendOfIsLattice_apply]
    rfl
  have hu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp <|
    Matrix.linearIndependent_cols_iff_isUnit.mp (he.symm ▸ (b.extendOfIsLattice ℚ).linearIndependent)
  refine ⟨D, hu, fun A hA => ?_⟩
  let x (j : Fin r) : L := ⟨A.mulVec (b j).val, hA _ (b j).property⟩
  let Z : Matrix (Fin r) (Fin r) ℤ := fun i j => b.repr (x j) i
  have h : A * D = D * Z.map (Int.castRingHom ℚ) := by
    ext i j
    change (x j).val i = ∑ k, (b k).val i * (b.repr (x j) k : ℚ)
    have hh := congrArg (fun v : L => v.val i) (b.sum_repr (x j)).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at hh
    simpa only [zsmul_eq_mul, mul_comm] using hh
  exact ⟨Z, by rw [mul_assoc, h, Matrix.nonsing_inv_mul_cancel_left D _ hu]⟩

variable {Γ}

/-- If the intersection of Γ with a group of integral changes of basis has
finite index in Γ, a single rational change of basis makes all of Γ integral. -/
theorem exists_integral_conjugate {H : Subgroup (RationalChange r)}
    (hH : ∀ h ∈ H, h.integral) (hi : H.relIndex Γ ≠ 0) :
    ∃ e : RationalChange r, ∀ t ∈ Γ, (e * t * e⁻¹).integral := by
  classical
  letI := orbitLattice_isLattice Γ hH hi
  obtain ⟨D, hD, h⟩ := exists_matrix (orbitLattice Γ)
  let e : RationalChange r :=
    { l := D⁻¹.map (algebraMap ℚ ℂ)
      v := D.map (algebraMap ℚ ℂ)
      lv := by rw [← Matrix.map_mul, Matrix.nonsing_inv_mul D hD]; simp
      vl := by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv D hD]; simp
      l_rat := fun i j => ⟨D⁻¹ i j, rfl⟩
      v_rat := fun i j => ⟨D i j, rfl⟩ }
  have hl (t : RationalChange r) (ht : t ∈ Γ) (i j : Fin r) :
      ∃ a : ℤ, (a : ℂ) = (e * t * e⁻¹).l i j := by
    obtain ⟨Z, hZ⟩ := h (ratMatrix t) (fun _ hx => orbitLattice_stable Γ ⟨t, ht⟩ hx)
    have he : (e * t * e⁻¹).l = (D⁻¹ * ratMatrix t * D).map (algebraMap ℚ ℂ) := by
      rw [mul_l, mul_l, inv_l, Matrix.map_mul, Matrix.map_mul, map_ratMatrix]
    exact ⟨Z i j, by rw [he, hZ]; simp⟩
  refine ⟨e, fun t ht => ⟨hl t ht, ?_⟩⟩
  rw [← inv_l, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  exact hl t⁻¹ (Γ.inv_mem ht)

end ZilberPink.Coordinates.RationalChange
