import ZilberPink.ZLMax
import ZilberPink.ArithmeticPatch

/-!
# Polynomial horizontal rows in fixed frame coordinates

Clear a single denominator on the frame graph. The resulting
equations in the tangent vector have fixed algebraic coefficients.
-/

namespace ZilberPink.Coordinates

open Filter MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] {d m n r : ℕ}

theorem RegularOverAlgebraics.cleared {z : Vec d → Vec m} {f : Vec d → I → ℂ}
    (h : ∀ i, RegularOverAlgebraics z (fun t => f t i)) :
    ∃ p : I → JetRing m, (∀ i e, IsAlgebraic ℚ ((p i).coeff e)) ∧
      ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, eval (z t) (p i) = c * f t i := by
  classical
  let ι := algebraMap (algebraicClosure ℚ ℂ) ℂ
  choose a b hb using h
  let p := fun i => MvPolynomial.map ι (a i * ∏ j ∈ Finset.univ.erase i, b j)
  refine ⟨p,fun i => Chow.algebraic_map _,?_⟩
  filter_upwards [eventually_all.mpr hb] with t ht
  let V := eval₂Hom ι (z t)
  refine ⟨∏ i, V (b i),Finset.prod_ne_zero_iff.mpr (fun i _ => (ht i).1),fun i => ?_⟩
  have he : f t i * V (b i) = V (a i) := (eq_div_iff (ht i).1).mp (ht i).2
  rw [show eval (z t) (p i) = V (a i * ∏ j ∈ Finset.univ.erase i, b j) from eval_map _ _ _,
    map_mul,map_prod,← he,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

namespace FrameTuple

def omega (Γ : Fin n → Mat r) (c : Mat r) : Matrix (Fin (r*r)) (Fin (n+r*r)) ℂ := fun ij =>
  Fin.append (fun l => (Γ l * c) (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2)
    (fun k => if k = ij then 1 else 0)

theorem omega_apply (Γ : Fin n → Mat r) (c : Mat r) (t : Vec (n+r*r)) (i j : Fin r) :
    (omega Γ c).mulVec t (finProdFinEquiv (i,j)) =
      (matrix n r t + (∑ l, base n r t l • Γ l) * c) i j := by
  rw [Finset.sum_mul]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,omega,Fin.append_left,Fin.append_right,
    Equiv.symm_apply_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    smul_mul_assoc,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,base,matrix]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem omega_zero (Γ : Fin n → Mat r) (c : Mat r) (t : Vec (n+r*r)) :
    (omega Γ c).mulVec t = 0 ↔ matrix n r t + (∑ l, base n r t l • Γ l) * c = 0 := by
  constructor
  · intro h
    ext i j
    rw [← omega_apply,h]
    rfl
  intro h
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [omega_apply,h]
  rfl

end FrameTuple

namespace BaseDeRham

variable {b : Vec d → Vec n} {c S : Vec d → Mat r} (D : BaseDeRham b c S)

theorem polynomial_rows :
    ∃ A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r)),
      (∀ i j e, IsAlgebraic ℚ ((A i j).coeff e)) ∧
      ∀ᶠ t in 𝓝 0, ∀ w, (A.map (eval (FrameTuple.pack (b t) (c t)))).mulVec w = 0 ↔
        FrameTuple.matrix n r w + (∑ i, FrameTuple.base n r w i • D.Γ t i) * c t = 0 := by
  let z := fun t => FrameTuple.pack (b t) (c t)
  have hΓ (k i j) : RegularOverAlgebraics z (fun t => D.Γ t k i j) := by
    obtain ⟨f,g,he⟩ := D.connectionRegular k i j
    refine ⟨rename (Fin.castAdd (r*r)) f,rename (Fin.castAdd (r*r)) g,?_⟩
    have hm (t) : z t ∘ Fin.castAdd (r*r) = b t := FrameTuple.base_pack _ _
    simpa only [eval₂_rename,hm] using he
  have hc (i j) : RegularOverAlgebraics z (fun t => c t i j) := by
    simpa only [z,FrameTuple.matrix_pack] using FrameTuple.regular_matrix n r z i j
  let T := fun t => FrameTuple.omega (D.Γ t) (c t)
  have ht (i j) : RegularOverAlgebraics z (fun t => T t i j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [T,FrameTuple.omega,Fin.append_left]
      exact RegularOverAlgebraics.matrix_mul (hΓ k) hc _ _
    simp only [T,FrameTuple.omega,Fin.append_right]
    split
    · exact ⟨1,1,by simp⟩
    · exact ⟨0,1,by simp⟩
  obtain ⟨p,hp,he⟩ := RegularOverAlgebraics.cleared (f := fun t (ij : Fin (r*r) × Fin (n+r*r)) =>
    T t ij.1 ij.2) (fun ij => ht ij.1 ij.2)
  let A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r)) := fun i j => p (i,j)
  refine ⟨A,fun i j => hp (i,j),?_⟩
  filter_upwards [he] with t h w
  obtain ⟨a,ha,hv⟩ := h
  have hh : A.map (eval (z t)) = a • T t := Matrix.ext fun i j => hv (i,j)
  rw [hh,Matrix.smul_mulVec,smul_eq_zero,or_iff_right ha]
  exact FrameTuple.omega_zero _ _ _

end BaseDeRham
end
end ZilberPink.Coordinates
