import ZilberPink.AVBased
import ZilberPink.BBTLegendreGroup

/-!
# Orienting a rank-two polarized integral system

A common reference marking and, if necessary, a unimodular
reflection make the polarization a positive multiple of the standard form.
-/

namespace ZilberPink.Coordinates.UpperCharts

open Set
noncomputable section

variable {a : Fin 2 → ℤ} {B : Mat 2} {Q : Matrix (Fin 2) (Fin 2) ℚ}

private def reflect : RationalChange 2 := by
  let T : Mat 2 := !![-1,0;0,1]
  have ht : T * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T,Matrix.mul_apply,Fin.sum_univ_two]
  have hr : ∀ i j, ∃ q : ℚ, (q : ℂ) = T i j := by
    intro i j
    refine ⟨(!![-1,0;0,1] : Matrix (Fin 2) (Fin 2) ℚ) i j,?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [T]
  exact ⟨T,T,ht,ht,hr,hr⟩

private theorem reflect_integral : reflect.integral := by
  have hr : ∀ i j, ∃ q : ℤ, (q : ℂ) = reflect.l i j := by
    intro i j
    refine ⟨(!![-1,0;0,1] : Matrix (Fin 2) (Fin 2) ℤ) i j,?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [reflect]
  exact ⟨hr,hr⟩

private theorem pairing_alternating (h : Polarized 1 a Q B) (u v : Vec 2) :
    pairing Q u v = (Q 1 0 : ℂ) * pairing form u v := by
  have he (i j : Fin 2) : Q i j = -Q j i := by simpa using h.parity i j
  have hd (i : Fin 2) : Q i i = 0 := by linarith only [he i i]
  rw [alternating]
  simp only [pairing,Fin.sum_univ_two,hd,he 0 1,Rat.cast_neg,Rat.cast_zero]
  ring

def PositiveForm (Q : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u v, pairing Q u v = (c : ℂ) * pairing form u v

theorem PositiveForm.polarized (hQ : PositiveForm Q) (h : Polarized 1 a Q B) :
    Polarized 1 a form B := by
  obtain ⟨c,hc,he⟩ := hQ
  have ha := UpperCharts.polarized (τ := Complex.I) (by simp)
  refine ⟨h.basis,ha.nondegenerate,ha.parity,h.realForm,?_,?_⟩
  · intro p q u v hu hv hn
    have hh := h.orthogonal _ _ _ _ hu hv hn
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  intro p u hu hn
  have hh := h.positive _ _ hu hn
  rw [he,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact pos_of_mul_pos_right hh hc.le

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem exists_positive_lattice (V : Variation M 2) (hw : V.weight = 1) (z : X) :
    ∃ D : V.ReferenceLattice z, D.e.integral ∧ PositiveForm (D.e.pushPairing D.Q) := by
  have h := V.polarized z z (V.covers z)
  rw [hw] at h
  let c : ℚ := V.Q z 1 0
  have hc : c ≠ 0 := by
    intro he
    have hp := h.parity 0 0
    norm_num at hp
    have hd : V.Q z 0 0 = 0 := by linarith
    exact h.nondegenerate (by rw [Matrix.det_fin_two,show V.Q z 1 0 = 0 from he,hd]; ring)
  rcases lt_or_gt_of_ne hc with hn | hp
  · let D := V.referenceLattice z reflect (by
      rintro _ ⟨γ,rfl⟩
      exact RationalChange.integral_comp (RationalChange.integral_comp reflect_integral
        (V.transportChange_integral γ)) ⟨reflect_integral.2,reflect_integral.1⟩)
    refine ⟨D,reflect_integral,-(c : ℝ),neg_pos.mpr (by exact_mod_cast hn),fun u v => ?_⟩
    change pairing (reflect.pushPairing (V.Q z)) u v = _
    rw [RationalChange.pairing_pushPairing,pairing_alternating h,alternating,alternating]
    simp [reflect,Matrix.mulVec,dotProduct,Fin.sum_univ_two,c]
    ring
  refine ⟨V.originalLattice z,(rational_GL (r := 2)).integralPoints.one_mem.1,(c : ℝ),by exact_mod_cast hp,fun u v => ?_⟩
  change pairing ((1 : RationalChange 2).pushPairing (V.Q z)) u v = _
  rw [RationalChange.pairing_pushPairing,show (1 : RationalChange 2).v = 1 from rfl,Matrix.one_mulVec,Matrix.one_mulVec]
  simpa [c] using pairing_alternating h u v

end
end ZilberPink.Coordinates.UpperCharts
