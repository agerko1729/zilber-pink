import ZilberPink.CycloComponents

/-!
# Elimination of a power of a rational parameter
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField}

abbrev value (x y : ℂ) : Polynomial (Polynomial E) →+* ℂ :=
  (evalRingHom y).comp (mapRingHom (eval₂RingHom (algebraMap E ℂ) x))

def liftTime (G : Polynomial (Polynomial E)) : Polynomial (Polynomial (Polynomial E)) :=
  G.eval₂ (mapRingHom (C.comp C)) (C X)

theorem liftTime_eval (G : Polynomial (Polynomial E)) (x y t : ℂ) :
    ((liftTime G).map (value x y)).eval t = (atValue G t).eval y := by
  let φ := value (E:=E) x y
  let τ := eval₂RingHom φ t
  rw [eval_map]
  change τ (G.eval₂ (mapRingHom (C.comp C)) (C X)) = _
  rw [hom_eval₂]
  have h₁ : τ (C X) = y := by simp [τ,φ,value]
  have h₂ : τ.comp (mapRingHom (C.comp C)) = eval₂RingHom (algebraMap E ℂ) t := by
    have h : φ.comp (C.comp C) = algebraMap E ℂ := by ext; simp [φ,value]
    apply RingHom.ext
    intro q
    change (q.map (C.comp C)).eval₂ φ t = _
    rw [eval₂_map,h]
    rfl
  rw [h₁,h₂,atValue,eval_map]

def eliminate (Q R : Polynomial E) (k : ℕ) (G : Polynomial (Polynomial E)) : Polynomial (Polynomial E) :=
  (C (C R)*X^k-C (C Q)).resultant (liftTime G) k (liftTime G).natDegree

theorem eliminate_iff (Q R : Polynomial E) {k : ℕ} (hk : 0 < k) (G : Polynomial (Polynomial E))
    {x y : ℂ} (hR : R.eval₂ (algebraMap E ℂ) x ≠ 0) :
    (atValue (eliminate Q R k G) x).eval y = 0 ↔
      ∃ t : ℂ, R.eval₂ (algebraMap E ℂ) x * t^k = Q.eval₂ (algebraMap E ℂ) x ∧ (atValue G t).eval y = 0 := by
  let φ := value (E:=E) x y
  let u := R.eval₂ (algebraMap E ℂ) x
  let v := Q.eval₂ (algebraMap E ℂ) x
  let f := C u*X^k-C v
  have hv (r : Polynomial E) : φ (C r) = r.eval₂ (algebraMap E ℂ) x := by simp [φ,value]
  have he : (C (C R)*X^k-C (C Q)).map φ = f := by
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_C,hv,hv]
  have hd : f.natDegree = k := by
    have hu : (C u*X^k).natDegree = k := by rw [natDegree_C_mul hR,natDegree_X_pow]
    exact (natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,hu]; exact hk)).trans hu
  have hf : f ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  change φ (eliminate Q R k G) = 0 ↔ _
  rw [eliminate,← resultant_map_map,he]
  have hx := common_root hf (show ((liftTime G).map φ).natDegree ≤ (liftTime G).natDegree from natDegree_map_le)
  rw [hd] at hx
  rw [hx]
  simp only [f,eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero,φ,liftTime_eval]
  rfl

end
end ZilberPink.CycloSpecialization
