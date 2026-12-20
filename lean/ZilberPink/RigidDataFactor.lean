import ZilberPink.RigidDataGauge

/-!
# Inserting a common linear factor in the numerator and denominator
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
variable {K : Type} [CommRing K]

def factorSlots (f : Slots d l → K) (a : K) : Slots d (l+1) → K :=
  let p := Polynomial.X-Polynomial.C a
  Sum.elim (fun i => (p * scalarPart f).coeff i.val)
    (Sum.elim (fun i => (p * matrixPart f i.1 i.2.1).coeff i.2.2.val) (fun _ => 0))

theorem map_factorSlots (f : Slots d l → K) (a : K) (φ : K →+* ℂ) :
    φ ∘ factorSlots f a = factorSlots (φ ∘ f) (φ a) := by
  let p := Polynomial.X-Polynomial.C a
  have hp : p.map φ = Polynomial.X - Polynomial.C (φ a) := by simp [p]
  funext t
  rcases t with i|i|i
  · change φ ((p*scalarPart f).coeff i.val) = _
    rw [← Polynomial.coeff_map,Polynomial.map_mul,hp,map_scalarPart]
    rfl
  · have he : (matrixPart f i.1 i.2.1).map φ = matrixPart (φ ∘ f) i.1 i.2.1 :=
      congrFun (congrFun (map_matrixPart φ f) i.1) i.2.1
    change φ ((p*matrixPart f i.1 i.2.1).coeff i.2.2.val) = _
    rw [← Polynomial.coeff_map,Polynomial.map_mul,hp,he]
    rfl
  exact map_zero φ

variable (f : Space d l) (a : ℂ)

theorem scalar_factor : scalarPart (factorSlots f a) = (Polynomial.X-Polynomial.C a)*scalarPart f := by
  let p := (Polynomial.X-Polynomial.C a)*scalarPart f
  have he : p.natDegree < l+1+1 := by
    have h := Polynomial.natDegree_mul_le (p:=Polynomial.X-Polynomial.C a) (q:=scalarPart f)
    rw [Polynomial.natDegree_X_sub_C] at h
    have hd : (scalarPart f).natDegree ≤ l := Family.poly_degree (f ∘ Sum.inl)
    unfold p
    omega
  change (∑ i : Fin (l+1+1), Polynomial.monomial i.val (p.coeff i.val)) = p
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (p.coeff i))]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial]
  exact (p.as_sum_range_C_mul_X_pow' he).symm

theorem matrix_factor : matrixPart (factorSlots f a) = (Polynomial.X-Polynomial.C a) • matrixPart f := by
  have h : Profile d ((↑(l+1):ℤ)-1) ((Polynomial.X-Polynomial.C a) • matrixPart f) := by
    rw [show (↑(l+1):ℤ)-1=1+((l:ℤ)-1) by omega]
    exact (matrix_profile f).smul (fun _ => by simp)
  exact h.assemble_coefficients

theorem denominator_factor (ha : a ∉ P) (hd : scalarPart f = polePolynomial P) :
    scalarPart (factorSlots f a) = polePolynomial (insert a P) := by
  rw [scalar_factor,hd]
  unfold polePolynomial
  rw [Finset.prod_insert ha]

theorem system_factor {z : ℂ} (hz : z ≠ a) :
    system d (l+1) (factorSlots f a,z) = system d l (f,z) := by
  unfold system
  rw [scalar_factor,matrix_factor]
  have he : evaluate ((Polynomial.X-Polynomial.C a) • matrixPart f) z =
      (z-a) • evaluate (matrixPart f) z := by
    ext i j
    change ((Polynomial.X-Polynomial.C a)*matrixPart f i j).eval z = _
    rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    rfl
  rw [he,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    _root_.mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hz),mul_one]

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
