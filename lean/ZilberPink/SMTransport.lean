import ZilberPink.AVOriginal
import ZilberPink.FMEquivalence

/-!
# Integral isometries on a saturated endomorphism subsystem
-/

namespace ZilberPink.Coordinates

open EndHodge Set

variable {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {B : Mat r} {C : Mat s} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem integralFlagTransports_nonempty_trans {A B C : Mat r}
    (h : (integralFlagTransports a Q Q A B).Nonempty)
    (h' : (integralFlagTransports a Q Q B C).Nonempty) :
    (integralFlagTransports a Q Q A C).Nonempty := by
  obtain ⟨e, he, heq, hes⟩ := h
  obtain ⟨f, hf, hfq, hfs⟩ := h'
  refine ⟨f.comp e, RationalChange.integral_comp hf he, ?_, ?_⟩
  · intro v u
    simp only [RationalChange.comp, ← Matrix.mulVec_mulVec, hfq, heq]
  intro p
  rw [RationalChange.comp_image, hes, hfs]

namespace IntegralEmbedding

variable (E : IntegralEmbedding (r*r) s)

private theorem integral_induced (e : RationalChange r) (hi : e.integral) :
    ∀ i j, ∃ n : ℤ, (n : ℂ) = (E.L * action e.l * E.A) i j := by
  obtain ⟨F, hF⟩ := E.exists_end_change e.reverse ⟨hi.2, hi.1⟩
  have h : (E.retract * F.entry).map (Int.castRingHom ℂ) = E.L * action e.l * E.A := by
    rw [Matrix.map_mul, Matrix.mul_assoc, ← show F.A = action e.l * E.A from hF]
    rfl
  exact fun i j => ⟨_, congrFun (congrFun h i) j⟩

theorem exists_induced_integral (e : RationalChange r) (hi : e.integral)
    (h : MapsTo (action e.l).mulVec E.space E.space) :
    ∃ f : RationalChange s, f.integral ∧ E.A * f.l = action e.l * E.A := by
  let A := E.L * action e.l * E.A
  let B := E.L * action e.v * E.A
  have he : E.A * A = action e.l * E.A := E.induce h
  have hB : B * A = 1 := by
    unfold B
    rw [Matrix.mul_assoc, he, Matrix.mul_assoc E.L, ← Matrix.mul_assoc (action e.v), ← action_mul,
      e.vl, action_one, Matrix.one_mul, E.LA]
  have hA : A * B = 1 := mul_eq_one_comm.mp hB
  have hl := E.integral_induced e hi
  have hv := E.integral_induced e.reverse ⟨hi.2,hi.1⟩
  have hrat (T : Mat s) (ht : ∀ i j, ∃ n : ℤ, (n : ℂ) = T i j) :
      ∀ i j, ∃ q : ℚ, (q : ℂ) = T i j := by
    intro i j
    obtain ⟨n,hn⟩ := ht i j
    exact ⟨n, by simpa only [Rat.cast_intCast] using hn⟩
  exact ⟨⟨A,B,hA,hB,hrat _ hl,hrat _ hv⟩, ⟨hl,hv⟩, he⟩

theorem exists_induced_flag (e : RationalChange r) (hi : e.integral)
    (h : MapsTo (action e.l).mulVec E.space E.space)
    (hq : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hB : Polarized w a Q B) (hC : C.det ≠ 0) (hc : E.Compatible (label a) (action B) b C) :
    ∃ D : Mat s, D.det ≠ 0 ∧ E.Compatible (label a) (action (e.l * B)) b D ∧
      (integralFlagTransports b (E.form (EndHodge.form Q)) (E.form (EndHodge.form Q)) C D).Nonempty := by
  obtain ⟨f,hf,he⟩ := E.exists_induced_integral e hi h
  let D := f.l * C
  have hd : D.det ≠ 0 := by
    rw [show D = _ from rfl, Matrix.det_mul]
    exact mul_ne_zero f.det_left_ne_zero hC
  have hB' := hB.of_rational_isometry hB e hq
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hh⟩ := e.l_rat i j
    simp [← hh]
  have hm := maps_of_orbit hB hB' hr fun _ => rfl
  have ha : E.Compatible (label a) (action (e.l * B)) b D := by
    apply WeightZeroMap.of_columns hd (action_det_ne hB'.basis)
    intro j
    unfold D
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc]
    exact hm.maps_piece (action_det_ne hB.basis) (action_det_ne hB'.basis) _
      (WeightZeroMap.maps_piece hc hC (action_det_ne hB.basis) _ (column_in_piece b C j))
  refine ⟨D,hd,ha,f,hf,?_,fun _ => (columnSpace_mul _ _ _).symm⟩
  intro v u
  simp only [E.pairing_form, Matrix.mulVec_mulVec, he]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact pairing_transport hB.nondegenerate hB.nondegenerate hq _ _

end IntegralEmbedding
end ZilberPink.Coordinates
