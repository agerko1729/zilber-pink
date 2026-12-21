import ZilberPink.BKUTorusSplit
import ZilberPink.ComplexRational

/-!
# Products indexed by the conjugate gradings

There is one factor for each distinct grading in the orbit. The
choice of a frame above it is immaterial. At orbit rank zero the
factors commute, so equivariant parameters give a rational product.
-/

namespace ZilberPink.Coordinates.RankZeroTorus

open Matrix MatrixWords Set
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}

def Index (w : ℤ) (a : Fin r → ℤ) (B : Mat r) := ↥(orbit (grade w a B))

def origin (w : ℤ) (a : Fin r → ℤ) (B : Mat r) : Index w a B :=
  ⟨grade w a B,RingEquiv.refl ℂ,rfl⟩

namespace Index

def aut (i : Index w a B) : ℂ ≃+* ℂ := i.property.choose
def frame (i : Index w a B) : Mat r := B.map i.aut

theorem basis (i : Index w a B) (hB : B.det ≠ 0) : i.frame.det ≠ 0 :=
  det_map_aut i.aut hB

theorem grading (i : Index w a B) (hB : B.det ≠ 0) : grade w a i.frame = i.val :=
  (map_grade w a hB i.aut).symm.trans i.property.choose_spec

def move (σ : ℂ ≃+* ℂ) (i : Index w a B) : Index w a B :=
  ⟨i.val.map σ,i.aut.trans σ,congrArg (fun A : Mat r => A.map σ) i.property.choose_spec⟩

def perm (σ : ℂ ≃+* ℂ) : Index w a B ≃ Index w a B where
  toFun := move σ
  invFun := move σ.symm
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ => σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (Matrix.ext fun _ _ => σ.apply_symm_apply _)

def factor (i : Index w a B) (u v : ℂ) := splitOperator w a i.frame u v

theorem factor_one (i : Index w a B) (hB : B.det ≠ 0) : i.factor 1 1 = 1 := by
  simp [factor,splitOperator,i.frame.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (i.basis hB))]

theorem factor_mem (i : Index w a B) (hB : B.det ≠ 0)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : i.factor u v ∈ pointGroup w a B :=
  conjugates_le w a hB i.aut ⟨u,v,hu,hv,rfl⟩

theorem factor_map (i : Index w a B) (hB : B.det ≠ 0) (σ : ℂ ≃+* ℂ) (u v : ℂ) :
    (i.factor u v).map σ = (move σ i).factor (σ u) (σ v) := by
  rw [factor,splitOperator_map w a (i.basis hB)]
  apply split_eq (det_map_aut σ (i.basis hB)) ((move σ i).basis hB)
  rw [←map_grade w a (i.basis hB),i.grading hB,(move σ i).grading hB]
  rfl

end Index

theorem origin_factor (hB : B.det ≠ 0) (u v : ℂ) :
    (origin w a B).factor u v = splitOperator w a B u v :=
  split_eq ((origin w a B).basis hB) hB ((origin w a B).grading hB) u v

theorem rationalChange_of_fixed (hB : B.det ≠ 0) (hf : ∀ σ : ℂ ≃+* ℂ, B.map σ = B) :
    ∃ e : RationalChange r, e.l = B := by
  have hi (σ : ℂ ≃+* ℂ) : B⁻¹.map σ = B⁻¹ := by
    have hh : B⁻¹.map σ = (B.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hB
    rw [hh,hf]
  have hu := isUnit_iff_ne_zero.mpr hB
  exact ⟨⟨B,B⁻¹,B.mul_nonsing_inv hu,B.nonsing_inv_mul hu,
    fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hf σ) i) j),
    fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hi σ) i) j)⟩,rfl⟩

private theorem fixed_product {κ : Type} [Fintype κ] (f : κ → Mat r)
    (σ : ℂ ≃+* ℂ) (π : κ ≃ κ) (hf : ∀ i, (f i).map σ = f (π i))
    (hc : ∀ i j, Commute (f i) (f j)) :
    ((Finset.univ.toList.map f).prod).map σ = (Finset.univ.toList.map f).prod := by
  classical
  have he (l : List κ) : ((l.map f).prod).map σ = ((l.map π).map f).prod := by
    induction l with
    | nil => exact Matrix.map_one _ σ.map_zero σ.map_one
    | cons i l ih => simp only [List.map_cons,List.prod_cons,Matrix.map_mul,ih,hf]
  let l : List κ := Finset.univ.toList
  have hn := Finset.nodup_toList (Finset.univ : Finset κ)
  have hp : List.Perm (l.map π) l := by
    refine (List.perm_ext_iff_of_nodup (hn.map π.injective) hn).mpr fun i => ?_
    simp [π.surjective i]
  have hh (s : List κ) : (s.map f).Pairwise Commute := by
    induction s with
    | nil => exact .nil
    | cons i s ih =>
      refine List.Pairwise.cons ?_ ih
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact hc i j
  exact (he l).trans ((hp.map f).prod_eq' (hh (l.map π)))

variable {Q : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)

include hB h₀ in
theorem norm_rational [Fintype (Index w a B)] (u v : Index w a B → ℂ)
    (hn : ∀ i, u i ≠ 0 ∧ v i ≠ 0)
    (hu : ∀ σ : ℂ ≃+* ℂ, ∀ i, u (Index.move σ i) = σ (u i))
    (hv : ∀ σ : ℂ ≃+* ℂ, ∀ i, v (Index.move σ i) = σ (v i)) :
    let T := (Finset.univ.toList.map (fun i : Index w a B => i.factor (u i) (v i))).prod
    T ∈ pointGroup w a B ∧ Commute (grade w a B) T ∧ ∃ e : RationalChange r, e.l = T := by
  let f := fun i : Index w a B => i.factor (u i) (v i)
  let hG := rational_pointGroup w a B hB.basis
  have hc (i j : Index w a B) : Commute (f i) (f j) :=
    split_commute (i.basis hB.basis) (j.basis hB.basis)
      (conjugate_commute hB h₀ i.aut j.aut) _ _ _ _
  have hm (l : List (Index w a B)) :
      (l.map f).prod ∈ pointGroup w a B ∧ Commute (grade w a B) (l.map f).prod := by
    induction l with
    | nil => exact ⟨hG.one_mem,Commute.one_right _⟩
    | cons i l ih =>
      have hd : Commute (grade w a i.frame) (grade w a B) :=
        conjugate_commute hB h₀ i.aut (RingEquiv.refl ℂ)
      have ht : Commute (grade w a B) (f i) :=
        (intertwine_split (i.basis hB.basis) (i.basis hB.basis) hd.eq _ _).symm
      exact ⟨hG.mul_mem _ (i.factor_mem hB.basis (hn i).1 (hn i).2) _ ih.1,ht.mul_right ih.2⟩
  obtain ⟨ht,hr⟩ := hm Finset.univ.toList
  refine ⟨ht,hr,rationalChange_of_fixed (hG.det_ne ht) fun σ => ?_⟩
  refine fixed_product f σ (Index.perm σ) ?_ hc
  intro i
  change (i.factor (u i) (v i)).map σ = (Index.move σ i).factor _ _
  rw [i.factor_map hB.basis,←hu,←hv]
  rfl

end
end ZilberPink.Coordinates.RankZeroTorus
