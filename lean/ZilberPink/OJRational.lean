import ZilberPink.OJPlucker
import ZilberPink.OJSpace
import ZilberPink.PluckerAction

/-!
# Recovering the interpolated line from the direct sum

A single matrix of rational polynomials in the scale,
independent of the input frame, gives the interpolated
Plücker line from any representative of the direct sum.
-/

/-!
## A matrix of rational polynomials on alternating tensors

With rational nodes the tensor power of the inverse
interpolation matrix has a common scalar denominator.
We clear it by taking the adjugate before specialization.
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix

noncomputable section

variable {l r : ℕ}

def copyMatrix {R : Type} [Zero R] (r : ℕ) (A : Matrix (Fin l) (Fin l) R) :
    Matrix (Index l r) (Index l r) R :=
  fun p q => if p.2 = q.2 then A p.1 q.1 else 0

theorem copyMatrix_mulVec (A : Matrix (Fin l) (Fin l) ℂ) (v : Space l r) :
    (copyMatrix r A).mulVec v = mix A v := by
  ext p
  change (∑ q, copyMatrix r A p q * v q) = ∑ i, A p.1 i * v (i,p.2)
  rw [Fintype.sum_prod_type]
  simp [copyMatrix, ite_mul]

def rationalNodes (a : Fin l → ℚ) : Fin l → ℂ := fun i => a i

theorem rationalNodes_injective {a : Fin l → ℚ} (ha : Function.Injective a) :
    Function.Injective (rationalNodes a) := fun _ _ h => ha (Rat.cast_injective h)

def polynomialNodes (a : Fin l → ℚ) : Matrix (Fin l) (Fin l) (Polynomial ℚ) :=
  vandermonde (fun i => Polynomial.C (a i) * Polynomial.X)

def evaluate (u : ℂ) : Polynomial ℚ →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) u

theorem evaluate_nodes (a : Fin l → ℚ) (u : ℂ) :
    (evaluate u).mapMatrix (polynomialNodes a) = nodes (rationalNodes a) u := by
  ext i j
  change evaluate u ((Polynomial.C (a i) * Polynomial.X)^j.val) = ((a i : ℂ) * u)^j.val
  simp [evaluate]

def clearedOperator (a : Fin l → ℚ) (r k : ℕ) :
    Matrix (Fin k → Index l r) (Fin k → Index l r) (Polynomial ℚ) :=
  fun p q => ∏ j, copyMatrix r (polynomialNodes a).adjugate (p j) (q j)

theorem evaluate_clearedOperator {a : Fin l → ℚ} (ha : Function.Injective a) (r k : ℕ)
    {u : ℂ} (hu : u ≠ 0) :
    (clearedOperator a r k).map (evaluate u) =
      (nodes (rationalNodes a) u).det^k • Plucker.power k (copyMatrix r (nodes (rationalNodes a) u)⁻¹) := by
  let T := nodes (rationalNodes a) u
  have hd : T.det ≠ 0 := (det_nodes (rationalNodes_injective ha) hu).ne_zero
  have he : (evaluate u).mapMatrix (polynomialNodes a).adjugate = T.det • T⁻¹ := by
    rw [RingHom.map_adjugate, evaluate_nodes, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
      mul_inv_cancel₀ hd, one_smul]
  have h (p q : Index l r) : evaluate u (copyMatrix r (polynomialNodes a).adjugate p q) =
      T.det * copyMatrix r T⁻¹ p q := by
    unfold copyMatrix
    by_cases h : p.2 = q.2
    · rw [if_pos h, if_pos h]
      exact congrFun (congrFun he p.1) q.1
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
  ext p q
  change evaluate u (∏ j, copyMatrix r (polynomialNodes a).adjugate (p j) (q j)) =
    T.det^k * ∏ j, copyMatrix r T⁻¹ (p j) (q j)
  simp only [map_prod, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

end
end ZilberPink.OrbitDescent.Jet

/-! ## Rational interpolation -/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

noncomputable section

variable {l r h : ℕ} {a : Fin l → ℚ} {B : Frame r h} {u : ℂ → ℂ}

def directColumn (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) : Index l h → Space l r :=
  evaluateFrame a s B ∘ Pi.basisFun ℂ (Index l h)

theorem directColumn_apply (a : Fin l → ℂ) (s : ℂ) (B : Frame r h) (k : Index l h) (p : Index l r) :
    directColumn a s B k p = if p.1 = k.1 then B (a p.1 * s) p.2 k.2 else 0 := by
  rw [directColumn, Function.comp_apply, Pi.basisFun_apply]
  change (B (a p.1 * s)).mulVec (fun j => (Pi.single k 1 : Space l h) (p.1,j)) p.2 = _
  by_cases hh : p.1 = k.1
  · have he : (fun j => (Pi.single k 1 : Space l h) (p.1,j)) = Pi.single k.2 1 := by
      ext j
      simp [Pi.single_apply, Prod.ext_iff, hh]
    rw [if_pos hh, he, mulVec_single_one]
    rfl
  · have he : (fun j => (Pi.single k 1 : Space l h) (p.1,j)) = 0 := by
      ext j
      exact Pi.single_eq_of_ne (fun e => hh (congrArg Prod.fst e)) _
    rw [if_neg hh, he, mulVec_zero]
    rfl

theorem represents_direct (a : Fin l → ℂ) (s : ℂ) (B : Frame r h)
    (hi : ∀ i, LinearIndependent ℂ (B (a i * s)).col) :
    Represents (plucker (directColumn a s B)) (evaluateFrame a s B).range := by
  have he : Function.Injective (evaluateFrame a s B) := by
    intro v w h
    ext p
    have hm : (B (a p.1 * s)).mulVec (fun j => v (p.1,j)) =
        (B (a p.1 * s)).mulVec (fun j => w (p.1,j)) := funext fun j => congrFun h (p.1,j)
    exact congrFun (mulVec_injective_iff.mpr (hi p.1) hm) p.2
  have hj : LinearIndependent ℂ (directColumn a s B) :=
    (Pi.basisFun ℂ (Index l h)).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr he)
  have hz := represents_plucker hj
  have hm : Submodule.span ℂ (Set.range (directColumn a s B)) = (evaluateFrame a s B).range := by
    rw [directColumn, Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top]
  rwa [hm] at hz

theorem eventually_represents_direct (a : Fin l → ℂ)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (hi : LinearIndependent ℂ (B 0).col) :
    ∀ᶠ s in 𝓝 0, Represents (plucker (directColumn a s B)) (evaluateFrame a s B).range := by
  have hh : ContinuousAt (fun z => (B z).col) 0 := continuousAt_pi.mpr fun j =>
    continuousAt_pi.mpr fun i => (hB i j).continuousAt
  have hs (i : Fin l) : ∀ᶠ s in 𝓝 0, LinearIndependent ℂ (B (a i * s)).col := by
    have ht : Tendsto (fun s : ℂ => a i * s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Continuous (fun s : ℂ => a i * s) by fun_prop).tendsto 0
    exact ht.eventually (hh.tendsto.eventually hi.eventually)
  exact (eventually_all.mpr hs).mono fun s hs => represents_direct a s B hs

theorem Represents.map_mix {z : PluckerVector l r h} {S : Submodule ℂ (Space l r)}
    (hz : Represents z S) (A : Matrix (Fin l) (Fin l) ℂ)
    (hA : Function.Injective (mix (r := r) A)) :
    Represents ((Plucker.power (l*h) (copyMatrix r A)).mulVec z) (S.map (mix A)) := by
  obtain ⟨C,hi,he,rfl⟩ := hz
  have hc : (copyMatrix r A * C).col = mix A ∘ C.col := by
    funext k
    exact copyMatrix_mulVec A (C.col k)
  refine ⟨copyMatrix r A * C, ?_, ?_, Plucker.minors_mul_left ..⟩
  · rw [hc]
    exact hi.map' (mix A) (LinearMap.ker_eq_bot.mpr hA)
  · rw [hc, Set.range_comp, ← Submodule.map_span, he]

theorem Represents.cleared {s t : ℂ} (ha : Function.Injective a) (ht : t ≠ 0)
    {w z : PluckerVector l r h} (hw : Represents w (evaluateFrame (rationalNodes a) s B).range)
    (hz : Represents z (sampledSpace (rationalNodes a) t s B)) :
    ∃ c : ℂ, c ≠ 0 ∧ ((clearedOperator a r (l*h)).map (evaluate t)).mulVec w = c • z := by
  let A := nodes (rationalNodes a) t
  have hA : IsUnit A.det := det_nodes (rationalNodes_injective ha) ht
  have hi : Function.Injective (mix (r := r) A⁻¹) := by
    intro v v' h
    have he := congrArg (mix A) h
    simpa only [mix_mul, mul_nonsing_inv _ hA, mix_one] using he
  have hy := hw.map_mix A⁻¹ hi
  obtain ⟨b,hb,he⟩ := (hz.eq_iff hy).mp rfl
  refine ⟨A.det^(l*h) * b, mul_ne_zero (pow_ne_zero _ hA.ne_zero) hb, ?_⟩
  rw [evaluate_clearedOperator ha r (l*h) ht, smul_mulVec, he, smul_smul]

/-- One polynomial operator works at every nearby nonzero
parameter for all representatives of the direct sum. -/
theorem rational_interpolation (ha : Function.Injective a) (hu : Scale u)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (hi : LinearIndependent ℂ (B 0).col) :
    ∀ᶠ s in 𝓝[≠] 0, ∀ w : PluckerVector l r h,
      Represents w (evaluateFrame (rationalNodes a) s B).range →
      ∃ c : ℂ, c ≠ 0 ∧ ((clearedOperator a r (l*h)).map (evaluate (u s))).mulVec w =
        c • plucker (sampledColumn (rationalNodes a) (u s) s B) := by
  have he := (plucker_specialization (rationalNodes_injective ha) hu hB hi).1
  filter_upwards [hu.eventually_ne_zero, he] with s hs he w hw
  exact Represents.cleared ha hs hw he

theorem rational_interpolation_direct (ha : Function.Injective a) (hu : Scale u)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (hi : LinearIndependent ℂ (B 0).col) :
    ∀ᶠ s in 𝓝[≠] 0, ∃ c : ℂ, c ≠ 0 ∧
      ((clearedOperator a r (l*h)).map (evaluate (u s))).mulVec (plucker (directColumn (rationalNodes a) s B)) =
        c • plucker (sampledColumn (rationalNodes a) (u s) s B) := by
  filter_upwards [rational_interpolation ha hu hB hi,
    (eventually_represents_direct (rationalNodes a) hB hi).filter_mono nhdsWithin_le_nhds] with s hs hm
  exact hs _ hm

end
end ZilberPink.OrbitDescent.Jet
