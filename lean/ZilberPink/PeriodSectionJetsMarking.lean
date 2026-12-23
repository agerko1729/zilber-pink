import ZilberPink.PeriodSectionJetsSpace
import ZilberPink.GaugePolynomialSampling

/-!
# Coordinates on the filtered Lie fibers at the nodes
-/

/-!
## Comparing two spaces of section jets

Equality of the two marked spaces at the sample points
gives a polynomial comparison and its inverse there. The
first derivatives give the horizontal equations at those
same points.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag DiskFlow
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {S : Finset ℂ} {a : Fin r → ℤ} {A B T U : ℂ → Mat r} {Q R : PolMat r} {z : ℂ}

theorem first_one (A : ℂ → Mat r) (z : ℂ) : first A 1 z = -A z := by
  have h := hasDerivAt_evaluate (1 : PolMat r) z
  rw [show evaluate (1 : PolMat r) = (fun _ => 1) from funext eval_one] at h
  rw [first,h.unique (hasDerivAt_const _ _),eval_one,mul_one,zero_sub]

theorem first_mul (h : Between A B (evaluate Q) z) (R : PolMat r) :
    first B (Q*R) z = evaluate Q z * first A R z := by
  have hh := hasDerivAt_evaluate (Q*R) z
  rw [show evaluate (Q*R) = (fun z => evaluate Q z * evaluate R z) from funext (evaluate_mul Q R)] at hh
  rw [first,hh.unique (h.fun_mul (hasDerivAt_evaluate R z)),evaluate_mul,first]
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

theorem record_eq : record S A T Q = record S B U R ↔ ∀ z ∈ S,
    T z * evaluate Q z = U z * evaluate R z ∧ T z * first A Q z = U z * first B R z := by
  constructor
  · intro h z hz
    exact ⟨Matrix.ext fun i j => congrFun h (⟨z,hz⟩,false,i,j),
      Matrix.ext fun i j => congrFun h (⟨z,hz⟩,true,i,j)⟩
  intro h
  funext ⟨z,k,i,j⟩
  cases k
  · exact congrArg (fun W : Mat r => W i j) (h _ z.property).1
  exact congrArg (fun W : Mat r => W i j) (h _ z.property).2

theorem space_le_of_comparison (hq : Q ∈ sections a)
    (h : ∀ z ∈ S, Between A B (evaluate Q) z ∧ U z * evaluate Q z = T z) :
    space S a A T ≤ space S a B U := by
  rintro _ ⟨R,hr,rfl⟩
  refine ⟨Q*R,mul_mem hq hr,record_eq.mpr fun z hz => ?_⟩
  rw [evaluate_mul,first_mul (h z hz).1,← mul_assoc,← mul_assoc,(h z hz).2]
  exact ⟨rfl,rfl⟩

theorem comparison_of_space_le (hu : ∀ z ∈ S, (U z).det ≠ 0) (he : space S a A T ≤ space S a B U) :
    ∃ Q ∈ sections a, ∀ z ∈ S, Between A B (evaluate Q) z ∧ U z * evaluate Q z = T z := by
  obtain ⟨Q,hq,h⟩ := he (show record S A T 1 ∈ space S a A T from ⟨1,one_mem a,rfl⟩)
  refine ⟨Q,hq,fun z hz => ?_⟩
  obtain ⟨hk,ht⟩ := record_eq.mp h z hz
  rw [eval_one,mul_one] at hk
  refine ⟨(hasDerivAt_evaluate Q z).congr_deriv ?_,hk⟩
  rw [first_one,first,← hk,mul_assoc] at ht
  have hh := congrArg (fun C : Mat r => (U z)⁻¹*C) ht
  simp only [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hu z hz)),mul_neg] at hh
  rw [sub_eq_iff_eq_add] at hh
  rw [hh]
  abel

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-!
## Arithmetic conjugation of the marked jet space
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {S : Finset ℂ} {a : Fin r → ℤ} {A T : ℂ → Mat r}

theorem conjugate_mul (σ : ArithmeticAut) (A B : ℂ → Mat r) :
    conjugate σ (fun z => A z * B z) = fun z => conjugate σ A z * conjugate σ B z :=
  funext fun _ => map_mul _ _ _

theorem first_map (σ : ArithmeticAut) (Q : PolMat r) :
    first (conjugate σ A) (mapPol σ Q) = conjugate σ (first A Q) := by
  have hd : derivative (mapPol σ Q) = mapPol σ (derivative Q) :=
    Matrix.ext fun _ _ => Polynomial.derivative_map ..
  funext z
  rw [first,hd,eval_mapPol,eval_mapPol]
  simp only [conjugate,first,map_mul,map_sub]

theorem record_map (hs : ∀ z ∈ S, IsAlgebraic ℚ z) (σ : ArithmeticAut) (Q : PolMat r) :
    record S (conjugate σ A) (conjugate σ T) (mapPol σ Q) = σ ∘ record S A T Q := by
  funext ⟨z,k,i,j⟩
  have hz := ArithmeticAut.fix σ.symm (hs _ z.property)
  change (conjugate σ T z.val * (if k then first (conjugate σ A) (mapPol σ Q) z.val
    else evaluate (mapPol σ Q) z.val)) i j = σ ((T z.val * (if k then first A Q z.val
    else evaluate Q z.val)) i j)
  rw [first_map,eval_mapPol]
  cases k <;> simp only [Bool.false_eq_true,↓reduceIte,conjugate,hz,← map_mul] <;> rfl

theorem act_mem (hs : ∀ z ∈ S, IsAlgebraic ℚ z) (σ : ArithmeticAut) {v : Index S r → ℂ}
    (hv : v ∈ space S a A T) : σ ∘ v ∈ space S a (conjugate σ A) (conjugate σ T) := by
  obtain ⟨Q,hq,rfl⟩ := hv
  exact ⟨mapPol σ Q,map_mem σ hq,record_map hs σ Q⟩

theorem algebraic_iff_eq (hs : ∀ z ∈ S, IsAlgebraic ℚ z) :
    AlgebraicSpace (space S a A T) ↔ ∀ σ : ArithmeticAut,
      space S a A T = space S a (conjugate σ A) (conjugate σ T) := by
  rw [algebraicSpace_iff]
  constructor
  · intro h σ
    apply le_antisymm
    · intro v hv
      have hk := act_mem hs σ (h σ.symm v hv)
      rwa [show σ ∘ (σ.symm ∘ v) = v from funext fun i => σ.apply_symm_apply _] at hk
    intro v hv
    have hk := act_mem hs σ.symm hv
    rw [conjugate_cancel,conjugate_cancel] at hk
    have hu := h σ _ hk
    rwa [show σ ∘ (σ.symm ∘ v) = v from funext fun i => σ.apply_symm_apply _] at hu
  intro h σ v hv
  rw [h σ]
  exact act_mem hs σ hv

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-!
## Adapted and split frames of the same filtered connection
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag DiskFlow
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {a : Fin r → ℤ} {A B T W : ℂ → Mat r} {U V : Data r} {b d : ℕ}

structure Frame (P : Finset ℂ) (A : ℂ → Mat r) (U : Data r) (b : ℕ) where
  Q : PolMat r
  R : PolMat r
  hQ : DegreeLE Q b
  hR : DegreeLE R (r*b)
  forward : Horizontal P (U none) A (evaluate Q)
  backward : Horizontal P A (U none) (evaluate R)
  left : ∀ z, evaluate R z * evaluate Q z = 1
  right : ∀ z, evaluate Q z * evaluate R z = 1

variable (D : Frame P A U b)

def Frame.mark (T : ℂ → Mat r) (z : ℂ) := T z * evaluate D.R z

def Frame.acted (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    Frame P (conjugate σ A) (act U σ) b where
  Q := mapPol σ D.Q
  R := mapPol σ D.R
  hQ := map_degree σ D.hQ
  hR := map_degree σ D.hR
  forward := by
    rw [eval_mapPol]
    exact D.forward.conjugated (regular_polynomial _) hp σ
  backward := by
    rw [eval_mapPol]
    exact D.backward.conjugated (regular_polynomial _) hp σ
  left z := by rw [eval_mapPol,eval_mapPol,conjugate,conjugate,← map_mul,D.left,map_one]
  right z := by rw [eval_mapPol,eval_mapPol,conjugate,conjugate,← map_mul,D.right,map_one]

theorem Frame.mark_acted (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) (T : ℂ → Mat r) :
    (D.acted hp σ).mark (conjugate σ T) = conjugate σ (D.mark T) := by
  funext z
  change conjugate σ T z * evaluate (mapPol σ D.R) z = _
  rw [eval_mapPol]
  exact (congrFun (conjugate_mul σ T (evaluate D.R)) z).symm

theorem Frame.compare (E : Frame P B V b) (hs : ∀ z ∈ S, z ∉ P)
    (hd : ∀ i j, a i - a j ≤ d) (hw : ∀ z ∈ S, (W z).det ≠ 0)
    (he : space S a A (D.mark T) ≤ space S a B (E.mark W)) :
    ∃ L : PolMat r, DegreeLE L (d+(r+1)*b) ∧ ∀ z ∈ S,
      Between (U none) (V none) (evaluate L) z ∧ W z * evaluate L z = T z := by
  have hn (z) (hz : z ∈ S) : (E.mark W z).det ≠ 0 := by
    rw [mark,det_mul]
    exact mul_ne_zero (hw z hz) (det_ne_zero_of_right_inverse (E.left z))
  obtain ⟨Q,hQ,h⟩ := comparison_of_space_le hn he
  refine ⟨E.R*Q*D.Q,((E.hR.mul (degreeLE hd hQ)).mul D.hQ).mono (le_of_eq (by ring)),fun z hz => ?_⟩
  have hh : evaluate (E.R*Q*D.Q) = (fun z => evaluate E.R z * evaluate Q z * evaluate D.Q z) :=
    funext fun t => by rw [evaluate_mul,evaluate_mul]
  rw [hh]
  refine ⟨between_mul (between_mul (E.backward z (hs z hz)) (h z hz).1) (D.forward z (hs z hz)),?_⟩
  rw [← mul_assoc,← mul_assoc]
  change E.mark W z * evaluate Q z * evaluate D.Q z = T z
  rw [(h z hz).2,mark,mul_assoc,D.left,mul_one]

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-! ## Markings at the nodes -/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {a : Fin r → ℤ} {U V C : Data r} {M N X Y : Mat r} {z : ℂ}

def AlgebraicBracket (S : Finset ℂ) (C : Data r) : Prop :=
  ∀ z ∈ S, ∀ i j k, IsAlgebraic ℚ (C (some i) z j k)

private theorem respects_map (σ : ArithmeticAut) (h : Respects a U V z M) :
    Respects a (act U σ) (act V σ) (σ z) (σ.toRingHom.mapMatrix M) := by
  constructor
  · intro i j hij
    change σ (M i j) = 0
    rw [h.1 i j hij,map_zero]
  intro u v
  have he (w : Vec r) : (σ.toRingHom.mapMatrix M).mulVec (σ ∘ w) = σ ∘ M.mulVec w :=
    funext fun i => (σ.toRingHom.map_mulVec M w i).symm
  have hs : Function.Surjective (fun w : Vec r => σ ∘ w) := fun w =>
    ⟨σ.symm ∘ w,funext fun i => σ.apply_symm_apply (w i)⟩
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  rw [bracket_acted,he,he,he,bracket_acted,h.2]

theorem agreement_map (σ : ArithmeticAut) (h : Agreement a U V z M N) :
    Agreement a (act U σ) (act V σ) (σ z) (σ.toRingHom.mapMatrix M) (σ.toRingHom.mapMatrix N) :=
  ⟨by rw [← map_mul,h.left,map_one],by rw [← map_mul,h.right,map_one],
    respects_map σ h.forward,respects_map σ h.backward⟩

theorem agreement_compare (h : Agreement a U C z M N) (k : Agreement a V C z X Y)
    {L K : Mat r} (he : X*L = M) (hf : M*K = X) : Agreement a U V z L K := by
  have hl : L = Y*M := by rw [← he,← mul_assoc,k.left,one_mul]
  have hk : K = N*X := by rw [← hf,← mul_assoc,h.left,one_mul]
  refine ⟨by rw [hk,mul_assoc,he,h.left],by rw [hl,mul_assoc,hf,k.left],?_,?_⟩
  · rw [hl]
    exact k.backward.comp h.forward
  rw [hk]
  exact h.backward.comp k.forward

variable {T W : ℂ → Mat r}

def Marking (S : Finset ℂ) (a : Fin r → ℤ) (U C : Data r) (T W : ℂ → Mat r) : Prop :=
  ∀ z ∈ S, Agreement a U C z (T z) (W z)

theorem Marking.acted (h : Marking S a U C T W) (hs : ∀ z ∈ S, IsAlgebraic ℚ z)
    (hc : AlgebraicBracket S C) (σ : ArithmeticAut) :
    Marking S a (act U σ) C (conjugate σ T) (conjugate σ W) := by
  intro z hz
  have ha := σ.fix (hs z hz)
  have hh := agreement_map σ (h z hz)
  rw [← conjugate_apply σ T z,← conjugate_apply σ W z,ha] at hh
  have he (i : Fin r) : act C σ (some i) z = C (some i) z := by
    unfold act conjugate
    rw [ArithmeticAut.fix σ.symm (hs z hz)]
    exact Matrix.ext fun j k => σ.fix (hc z hz i j k)
  have hb (u v : Vec r) : bracket (act C σ) z u v = bracket C z u v := by
    simp only [bracket,he]
  refine ⟨hh.left,hh.right,⟨hh.forward.1,?_⟩,hh.backward.1,?_⟩
  · simpa only [hb] using hh.forward.2
  simpa only [hb] using hh.backward.2

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
