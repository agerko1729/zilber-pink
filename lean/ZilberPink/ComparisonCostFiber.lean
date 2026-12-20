import ZilberPink.ComparisonCostEquations

/-!
# Arithmetic cost in scalar fibers of a complex polynomial system

At an algebraic point in a fiber, a single other algebraic value
outside that fiber suffices for the estimate. The multiplier is
uniform in the point and depends on the fixed complex equations.
-/

namespace ZilberPink.Precision

open Coordinates MvPolynomial Set Filter Separation
noncomputable section

variable {n : ℕ}

theorem finite_root_cost (S : Finset (JetRing (n+1))) (hs : ∀ p ∈ S, ∀ i, IsAlgebraic ℚ (p.coeff i)) :
    ∃ C : ℕ, ∀ (t : Vec n) (w : ℂ) (p : JetRing (n+1)), p ∈ S → specializeHead p t ≠ 0 → (specializeHead p t).eval w = 0 →
      ∀ {d u : ℕ}, Locus.ArithmeticCost t d u → Locus.ArithmeticCost (fun _ : Fin 1 => w) (C*d) (C*(1+u)) := by
  classical
  obtain ⟨b,_,hb⟩ := exists_common_budget (p := fun (_ : ℕ) (p : S) => p.val) tendsto_id
    (fun p => lowHeight_const tendsto_id (hs p.val p.property))
  obtain ⟨a,B,hB,D,hb,hd,hd',hp⟩ := hb.exists
  letI := hB
  let C := max (b a * b a) (liftCost n (b a))
  refine ⟨C,?_⟩
  rintro t' w p hm hn hr d u ⟨E,hE,hg,ht,he,hh⟩
  letI := hE
  obtain ⟨hdeg,hclear⟩ := hp ⟨p,hm⟩
  let A := E ⊔ B
  have : NumberField A := NumberField.of_module_finite ℚ A
  obtain ⟨J,hJ,hle,hy,hjd⟩ := field_of_specializations (L := A) (p := fun _ : Fin 1 => p)
    (t := t') (y := fun _ => w) hd hd' (fun _ => ⟨hdeg,hclear⟩) le_sup_right
    (fun i => (show E ≤ A from le_sup_left) (ht i)) (fun _ => ⟨hn,hr⟩)
  refine ⟨J,hJ,hg.trans (le_sup_left.trans hle),hy,?_,?_⟩
  · rw [pow_one] at hjd
    calc
      _ ≤ Module.finrank ℚ A * b a := hjd
      _ ≤ (d * b a) * b a := Nat.mul_le_mul_right _
        ((IntermediateField.finrank_sup_le E B).trans (Nat.mul_le_mul he hb))
      _ = (b a * b a)*d := by ring
      _ ≤ C*d := Nat.mul_le_mul_right _ (le_max_left _ _)
  intro F hF hf v hv i
  letI := hF
  have ht' : E ≤ F := le_sup_left.trans (hle.trans hf)
  let t : Fin n → F := fun i => ⟨_,ht' (ht i)⟩
  have hz : (specializeHead p (algebraMap F ℂ ∘ t)).eval (algebraMap F ℂ (v i)) = 0 := by
    rw [show algebraMap F ℂ (v i) = w from congrFun hv i]
    exact hr
  exact (heightLE_specialization hdeg hd hd' hclear (le_sup_right.trans (hle.trans hf))
    (hh F ht' t rfl) hn hz).mono (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem Locus.ArithmeticCost.algebraic {t : Vec n} {d u : ℕ} (h : Locus.ArithmeticCost t d u) (i : Fin n) :
    IsAlgebraic ℚ (t i) := by
  obtain ⟨J,hJ,_,ht,_⟩ := h
  letI := hJ
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨_,ht i⟩ : J)).algHom J.val

theorem algebraic_fiber_cost (E : Set (JetRing (n+1))) :
    ∃ C : ℕ, ∀ {t : Vec n} {d u : ℕ}, Locus.ArithmeticCost t d u →
      ∀ {w : ℂ}, IsAlgebraic ℚ w → (∀ p ∈ E, eval (Fin.cons w t) p = 0) →
        (∃ y, IsAlgebraic ℚ y ∧ ∃ p ∈ E, eval (Fin.cons y t) p ≠ 0) →
        Locus.ArithmeticCost (fun _ : Fin 1 => w) (C*d) (C*(1+u)) := by
  obtain ⟨F,hF,he⟩ := exists_tests_on_algebraic_tuples E
  obtain ⟨C,hC⟩ := finite_root_cost F hF
  refine ⟨C,?_⟩
  rintro t d u ht w hw hh ⟨y,hy,p,hp,hn⟩
  have h (z : ℂ) (hz : IsAlgebraic ℚ z) := he (Fin.cons z t) (Fin.forall_fin_succ.mpr ⟨hz,ht.algebraic⟩)
  have hv (q : JetRing (n+1)) (z : ℂ) : (specializeHead q t).eval z = eval (Fin.cons z t) q := by
    rw [specializeHead,← eval_eq_eval_mv_eval']
  have hf : ∃ q ∈ F, specializeHead q t ≠ 0 := by
    by_contra! h'
    apply hn
    apply (h y hy).mpr _ p hp
    intro q hq
    rw [← hv,h' q hq,Polynomial.eval_zero]
  obtain ⟨q,hq,hne⟩ := hf
  exact hC _ _ _ hq hne ((hv q w).trans ((h w hw).mp hh q hq)) ht

end
end ZilberPink.Precision
