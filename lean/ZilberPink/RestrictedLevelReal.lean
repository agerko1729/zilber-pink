import ZilberPink.RestrictedLevelComponents
import ZilberPink.RealConnectedGroup
import ZilberPink.FrameTuple

/-! Finitely many connected components of the real points of a rational group. -/

namespace ZilberPink.Coordinates

open Set Function MvPolynomial Precision Precision.RealSampling
noncomputable section

variable {r : ℕ}

private abbrev index : Fin r × Fin r → Fin (1+r*r) := fun i => Fin.natAdd 1 (finProdFinEquiv i)
private abbrev readMatrix := FrameTuple.matrix 1 r
private abbrev Poly (r : ℕ) := MvPolynomial (Fin (1+r*r)) ℚ

private def genericMatrix (r : ℕ) : Matrix (Fin r) (Fin r) (Poly r) :=
  fun i j => X (index (i,j))

private def invEquation (r : ℕ) : Poly r :=
  X (Fin.castAdd (r*r) (0 : Fin 1)) * (genericMatrix r).det - 1

private theorem inv_eval (x : Vec (1+r*r)) :
    eval₂ (algebraMap ℚ ℂ) x (invEquation r) = FrameTuple.base 1 r x 0 * (readMatrix x).det - 1 := by
  let φ := eval₂Hom (algebraMap ℚ ℂ) x
  have hm : φ.mapMatrix (genericMatrix r) = readMatrix x := Matrix.ext fun _ _ => eval₂_X ..
  change φ (_ * _ - 1) = _
  rw [map_sub,map_mul,map_one,RingHom.map_det,hm]
  exact congrArg (fun z => z * (readMatrix x).det - 1) (eval₂_X ..)

private theorem exists_matrix_piece {G : Set (Mat r)} (hG : RationalGroup G) :
    ∃ E : Finset (MvPolynomial (Fin (1+r*r)) ℂ),
      (∀ p ∈ E, ∀ a, IsAlgebraic ℚ (p.coeff a)) ∧ readMatrix '' RealSampling.piece id E ∅ ∅ = realPoints G := by
  classical
  obtain ⟨F,hF⟩ := hG.finite_equations
  let T : Finset (Poly r) := insert (invEquation r) (F.image (rename index))
  let E := T.image (MvPolynomial.map (algebraMap ℚ ℂ))
  refine ⟨E,?_,?_⟩
  · intro p hp a
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    rw [coeff_map]
    exact isAlgebraic_algebraMap _
  have htest (x : Vec (1+r*r)) : x ∈ RealSampling.piece id E ∅ ∅ ↔ star x = x ∧
      FrameTuple.base 1 r x 0 * (readMatrix x).det = 1 ∧
        ∀ p ∈ F, eval₂ (algebraMap ℚ ℂ) (fun ij => readMatrix x ij.1 ij.2) p = 0 := by
    simp only [RealSampling.piece,mem_setOf_eq,id_eq,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,
      E,T,Finset.forall_mem_image,Finset.forall_mem_insert,eval_map,inv_eval,sub_eq_zero,eval₂_rename]
    rfl
  ext A
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hr,hi,hh⟩ := (htest x).mp hx
    exact ⟨(hF _).mpr ⟨right_ne_zero_of_mul_eq_one hi,hh⟩,Matrix.ext fun i j => congrFun hr (index (i,j))⟩
  rintro ⟨hA,hr⟩
  have hdet : star A.det = A.det := by
    change (starRingEnd ℂ) A.det = _
    exact (RingHom.map_det _ _).trans (congrArg Matrix.det hr)
  let x := FrameTuple.pack (fun _ : Fin 1 => A.det⁻¹) A
  have hm : readMatrix x = A := FrameTuple.matrix_pack _ _
  refine ⟨x,(htest x).mpr ⟨?_,?_⟩,hm⟩
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Pi.star_apply,x,FrameTuple.pack,Fin.append_left,star_inv₀,hdet]
    · simp only [Pi.star_apply,x,FrameTuple.pack,Fin.append_right]
      exact congrFun (congrFun hr _) _
  rw [hm,FrameTuple.base_pack]
  exact ⟨inv_mul_cancel₀ (hG.det_ne hA),(hF _).mp hA |>.2⟩

theorem RationalGroup.exists_real_component_reps {G : Set (Mat r)} (hG : RationalGroup G) :
    ∃ F : Set (Mat r), F.Finite ∧ ∀ A ∈ realPoints G,
      ∃ B ∈ F, B ∈ connectedComponentIn (realPoints G) A := by
  obtain ⟨E,hE,he⟩ := exists_matrix_piece hG
  obtain ⟨F,hF,hc⟩ := exists_finite_component_reps E ∅ ∅ hE (by simp) (by simp)
  refine ⟨readMatrix '' F,hF.image _,?_⟩
  rw [← he]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hc x hx
  have hr : Continuous (readMatrix (r := r)) := continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have h : IsPreconnected (readMatrix '' connectedComponentIn (RealSampling.piece id E ∅ ∅) x) :=
    isPreconnected_connectedComponentIn.image _ hr.continuousOn
  exact ⟨_,⟨y,hy,rfl⟩,h.subset_connectedComponentIn ⟨x,mem_connectedComponentIn hx,rfl⟩
    (image_mono (connectedComponentIn_subset _ _)) ⟨y,hy',rfl⟩⟩

end
end ZilberPink.Coordinates
