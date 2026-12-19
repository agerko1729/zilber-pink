import ZilberPink.AVVariation

/-!
# Integral subsystems of an integral subsystem

An integral retraction composes in the opposite order.
The iterated subsystem keeps its labels, splitting frames
and period tests in the ambient variation.
-/

namespace ZilberPink.Coordinates

open Set Module

variable {r s t : ℕ}

namespace IntegralEmbedding

variable (E : IntegralEmbedding r s) (F : IntegralEmbedding s t)

@[simp] theorem finrank_space : finrank ℂ E.space = s := by
  unfold space
  rw [LinearMap.finrank_range_of_inj (f := E.A.mulVecLin) E.injective]
  simp

def comp : IntegralEmbedding r t where
  entry := E.entry * F.entry
  retract := F.retract * E.retract
  left_inv := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E.retract, E.left_inv, Matrix.one_mul, F.left_inv]

@[simp] theorem comp_A : (E.comp F).A = E.A * F.A := by
  unfold A
  change (E.entry * F.entry).map _ = _
  rw [Matrix.map_mul]

theorem space_comp : (E.comp F).space = F.space.map E.A.mulVecLin := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨F.A.mulVec v, F.mem_space v, ?_⟩
    change E.A.mulVec (F.A.mulVec v) = (E.comp F).A.mulVec v
    rw [comp_A, Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨v, ?_⟩
    change (E.comp F).A.mulVec v = E.A.mulVec (F.A.mulVec v)
    rw [comp_A, Matrix.mulVec_mulVec]

theorem space_comp_le : (E.comp F).space ≤ E.space := by
  rw [space_comp]
  rintro _ ⟨v, _, rfl⟩
  exact E.mem_space v

end IntegralEmbedding

namespace Variation.Subsystem

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {V : Variation M r}
    {E : IntegralEmbedding r s} {F : IntegralEmbedding s t}
    (D : V.Subsystem E) (H : D.variation.Subsystem F)

noncomputable def comp : V.Subsystem (E.comp F) where
  weight := D.weight
  label := H.label
  H := H.H
  basis := H.basis
  compatible i x hx z hz := by
    have he := H.compatible i x hx z hz
    change F.A * _ = torusOperator 0 D.label (D.H i x) z * F.A at he
    rw [IntegralEmbedding.comp_A, Matrix.mul_assoc, he, ← Matrix.mul_assoc, D.compatible i x hx z hz,
      Matrix.mul_assoc]
  invariant i j x hi hj := by
    rw [E.space_comp F]
    rintro _ ⟨v, hv, rfl⟩
    have ht := H.invariant i j x hi hj hv
    refine ⟨_, ht, ?_⟩
    change E.A.mulVec (((D.change i j x).map (Int.castRingHom ℂ)).mulVec v) =
      (V.transition hi hj).l.mulVec (E.A.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, D.intertwine_change hi hj]

theorem comp_variation : (D.comp H).variation = H.variation := by
  unfold variation
  congr 1
  · funext i j x
    change (F.retract * E.retract) * V.change i j x * (E.entry * F.entry) =
      F.retract * (E.retract * V.change i j x * E.entry) * F.entry
    simp only [Matrix.mul_assoc]
  · funext i
    change (E.comp F).form (V.Q i) = F.form (E.form (V.Q i))
    simp only [IntegralEmbedding.form, IntegralEmbedding.comp, Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]

variable [IrreducibleSpace X]

theorem comp_data : (D.comp H).variation.data = H.variation.data := rfl

theorem comp_period (Z : Subvariety X) : (D.comp H).variation.data.p Z = H.variation.data.p Z := rfl

end Variation.Subsystem
end ZilberPink.Coordinates
