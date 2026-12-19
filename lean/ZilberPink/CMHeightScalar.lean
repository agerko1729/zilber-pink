import ZilberPink.ADCEquations
import ZilberPink.TupleSpecialization
import ZilberPink.CMHeightChartCost

/-!
# Degree and height of a scalar defined by an arithmetic graph

The specialization of some graph equation must be nonzero,
since the graph has exactly one value. A finite list works
uniformly on the chart by Noetherianity.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Precision MvPolynomial Separation
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : X → ℂ}

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

theorem ScalarEquations.finite_tests (h : M.ScalarEquations f ι) (j : Fin n) :
    ∃ S : Finset (JetRing (n+1)), (∀ p ∈ S, ∀ e, IsAlgebraic ℚ (p.coeff e)) ∧
      ∀ x, M.rep x j ≠ 0 → ∃ p ∈ S, specializeHead p (M.chart j x) ≠ 0 ∧
        (specializeHead p (M.chart j x)).eval (f x) = 0 := by
  classical
  obtain ⟨E,hE⟩ := h j
  let V := (finSuccEquiv K n).symm '' E
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset V).mp
    (IsNoetherian.noetherian (Ideal.span V))
  have hv (p : MvPolynomial (Fin (n+1)) K) (t : Vec n) (w : ℂ) :
      (specializeHead (MvPolynomial.map ι p) t).eval w = Specialization.value (Fin.cons w t) p := by
    rw [specializeHead,← eval_eq_eval_mv_eval',eval_map]
    rfl
  refine ⟨T.image (MvPolynomial.map ι),?_,fun x hx => ?_⟩
  · intro p hp e
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    rw [coeff_map]
    exact mem_algebraicClosure_iff.mp (q.coeff e).property
  let t := M.chart j x
  have hr (p) (hp : p ∈ T) : (specializeHead (MvPolynomial.map ι p) t).eval (f x) = 0 := by
    rw [hv,Specialization.value_cons]
    obtain ⟨q,hq,rfl⟩ := hT hp
    rw [AlgEquiv.apply_symm_apply]
    exact (hE x hx _).mp rfl q hq
  have hn : ∃ p ∈ T, specializeHead (MvPolynomial.map ι p) t ≠ 0 := by
    by_contra! hn
    let w := f x+1
    have hv' : Ideal.span V ≤ RingHom.ker (Specialization.value (Fin.cons w t)) := by
      refine he.le.trans (Submodule.span_le.mpr ?_)
      intro p hp
      change Specialization.value (Fin.cons w t) p = 0
      rw [← hv,hn _ hp,Polynomial.eval_zero]
    have hw : w = f x := by
      refine (hE x hx _).mpr fun q hq => ?_
      have hh : Specialization.value (Fin.cons w t) ((finSuccEquiv K n).symm q) = 0 :=
        hv' (Ideal.subset_span ⟨q,hq,rfl⟩)
      rwa [Specialization.value_cons,AlgEquiv.apply_symm_apply] at hh
    exact (add_ne_left.mpr one_ne_zero) hw
  obtain ⟨p,hp,hn⟩ := hn
  exact ⟨_,Finset.mem_image_of_mem _ hp,hn,hr p hp⟩

theorem ScalarEquations.value_cost (h : M.ScalarEquations f ι) (j : Fin n) :
    ∃ C : ℕ, ∀ {x : X} {d u : ℕ}, M.rep x j ≠ 0 → Locus.ArithmeticCost (M.chart j x) d u →
      Locus.ArithmeticCost (fun _ : Fin 1 => f x) (C*d) (C*(1+u)) := by
  classical
  obtain ⟨S,hs,hx⟩ := h.finite_tests j
  obtain ⟨b,_,hb⟩ := exists_common_budget (p := fun (_ : ℕ) (p : S) => p.val) tendsto_id
    (fun p => lowHeight_const tendsto_id (hs p.val p.property))
  obtain ⟨a,B,hB,D,hb,hd,hd',hp⟩ := hb.exists
  letI := hB
  let C := max (b a * b a) (liftCost n (b a))
  refine ⟨C,?_⟩
  rintro x d u hj ⟨E,hE,hg,ht,he,hh⟩
  letI := hE
  obtain ⟨p,hm,hn,hr⟩ := hx x hj
  obtain ⟨hdeg,hclear⟩ := hp ⟨p,hm⟩
  let A := E ⊔ B
  have : NumberField A := NumberField.of_module_finite ℚ A
  obtain ⟨J,hJ,hle,hy,hjd⟩ := field_of_specializations (L := A) (p := fun _ : Fin 1 => p)
    (t := M.chart j x) (y := fun _ => f x) hd hd' (fun _ => ⟨hdeg,hclear⟩) le_sup_right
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
    rw [show algebraMap F ℂ (v i) = f x from congrFun hv i]
    exact hr
  exact (heightLE_specialization hdeg hd hd' hclear (le_sup_right.trans (hle.trans hf))
    (hh F ht' t rfl) hn hz).mono (Nat.mul_le_mul_right _ (le_max_right _ _))

end
end ZilberPink.Coordinates.ProjectiveModel
