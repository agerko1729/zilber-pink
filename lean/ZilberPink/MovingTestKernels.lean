import ZilberPink.ACZModel

/-!
# Weight kernels of the model for integral descent

This version of the construction in `ACZModel` records the
kernel of every cutoff to compare limiting filtrations.
Integral cutoffs detect the nonnegative and successive
negative weights. Complex quotient maps detect the
middle Hodge step modulo the remaining lower weights.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

theorem Relations.exists_model_with_kernels (D : Chains N) (h : Relations w a Q B N D.Y) {L : Mat r}
    (hl : Leading D a L B) (hN : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    (ht : ∀ p, MapsTo N.mulVec (step a L p) (step a L (p-1))) {p : ℤ} (hw : w = 2*p) :
    ∃ (A : WeightDescent.Model (Fin r)) (c : ℂ),
      A.W = D.level 0 ∧ A.N = N.mulVecLin ∧ A.J 0 = (c • D.cutoff (-1)).mulVecLin ∧
      (∀ j, (A.J j).ker = D.level (-(j:ℤ)-1)) ∧
      (∀ j v, v ∈ step a L p → A.P j v = 0) ∧ ∀ v, A.P A.d v = 0 → v ∈ step a L p := by
  classical
  obtain ⟨d,hd⟩ := D.exists_bottom
  let f := fun j : ℕ => -(j:ℤ)-1
  have hs (j) : f (j+1) = f j - 1 := by unfold f; omega
  choose c hc hi using fun j => D.integral_cutoff hN (f j)
  let J := fun j => (c j • D.cutoff (f j)).mulVecLin
  have hJ (j) (v : Vec r) : J j v = 0 ↔ v ∈ D.level (f j) := by
    change (c j • D.cutoff (f j)).mulVec v = 0 ↔ _
    rw [smul_mulVec,smul_eq_zero,or_iff_right (hc j),D.cutoff_zero,D.mem_level]
  let T := fun j => stepSpace a L p ⊔ D.level (f j)
  choose U hU using fun j => (T j).exists_isCompl
  let P := fun j => (U j).projection (T j) (hU j).symm
  have hP (j) (v : Vec r) : P j v = 0 ↔ v ∈ stepSpace a L p ⊔ D.level (f j) :=
    Submodule.projection_apply_eq_zero_iff (hU j).symm
  have hb : D.level (f d) = ⊥ := hd
  have hlast : Function.Injective (J d) := LinearMap.ker_eq_bot.mp (by
    ext v
    rw [LinearMap.mem_ker,hJ,hb])
  let A : WeightDescent.Model (Fin r) :=
    { d := d
      W := D.level 0
      N := N.mulVecLin
      J := J
      P := P
      real := fun v hv => (star_action h.n.1 v).trans (congrArg N.mulVec hv)
      integral := fun j _ => hi j
      last := hlast
      first := fun _ hu => (hJ _ _).mpr (D.level_mono (by simp [f]) (D.lowers_level _ hu))
      nested := fun j _ _ hu => (hJ _ _).mpr (D.level_mono (by rw [hs]; omega) ((hJ (j+1) _).mp hu))
      lowers := fun j _ _ hu => (hJ _ _).mpr (D.level_mono (by rw [hs]; omega)
        (D.lowers_level _ ((hJ j _).mp hu)))
      tests := fun j _ _ hu => (hP j _).mpr (Submodule.mem_sup_right ((hJ j _).mp hu))
      opposed := by
        intro j _ u hu hru hfu hn v hrv hv hf
        change J (j+1) v = 0 ∧ J (j+1) (N.mulVec u) = 0
        rw [hJ,hJ,hs]
        have hz := (hP (j+1) _).mp hf
        rw [hs] at hz
        exact h.independent D ht hl hw (by unfold f; omega) hu hru
          ((hP j _).mp hfu) ((hJ j _).mp hn) hrv ((hJ j _).mp hv) hz }
  refine ⟨A,c 0,rfl,rfl,rfl,fun j => Submodule.ext (hJ j),fun j v hv => (hP j v).mpr (Submodule.mem_sup_left hv),?_⟩
  intro v hv
  have he := (hP d v).mp hv
  rw [hb,sup_bot_eq] at he
  exact he

end
end ZilberPink.Coordinates.SplitLimit
