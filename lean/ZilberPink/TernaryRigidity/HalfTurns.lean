import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Half-turns and incidence in dimension three

The reverse-word relation detects collinear projective axes when the first two are
nonorthogonal. The implication survives small perturbations of the involutions.
-/

namespace ZilberPink.HalfTurns
open Matrix
noncomputable section
variable {K : Type} [Field K]
abbrev M3 (K : Type) := Matrix (Fin 3) (Fin 3) K

def SO (Q : M3 K) : Subgroup (M3 K)ˣ where
  carrier := {U | U.val.transpose*Q*U.val = Q ∧ U.val.det=1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change (u.val*v.val).transpose*Q*(u.val*v.val)=Q ∧ (u.val*v.val).det=1
    constructor
    · rw [transpose_mul, mul_assoc v.val.transpose,←mul_assoc _ u.val, mul_assoc v.val.transpose,
        hu.1, hv.1]
    rw [det_mul, hu.2, hv.2, one_mul]
  inv_mem' {u} hu := by
    have he : u.val*u⁻¹.val=1 := u.val_inv
    change u⁻¹.val.transpose*Q*u⁻¹.val = Q ∧ u⁻¹.val.det = 1
    constructor
    · nth_rw 1 [←hu.1]
      rw [←mul_assoc,←mul_assoc,←transpose_mul, he, transpose_one, one_mul, mul_assoc, he, mul_one]
    have h := congrArg det he
    simpa only [det_mul, hu.2, one_mul, det_one] using h

theorem det_sq {Q M : M3 K} (hq : Q.det ≠ 0) (h : M.transpose*Q*M=Q) : M.det^2=1 := by
  have ht := congrArg det h
  rw [det_mul, det_mul, det_transpose] at ht
  apply mul_right_cancel₀ hq
  linear_combination ht

def normalize : M3 K →* M3 K where
  toFun U := U.det • U
  map_one' := by simp
  map_mul' _ _ := by rw [det_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem normalize_mem {Q U : M3 K} (hq : Q.det ≠ 0) (h : U.transpose*Q*U = Q) :
    (normalize U).transpose*Q*(normalize U)=Q ∧ (normalize U).det=1 := by
  have ht := det_sq hq h
  change (U.det • U).transpose*Q*(U.det • U)=Q ∧ (U.det • U).det=1
  constructor
  · rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,←pow_two, ht, one_smul, h]
  rw [det_smul, Fintype.card_fin, show U.det^3 * U.det = (U.det^2)^2 by ring, ht, one_pow]

theorem SO.scalar {Q : M3 K} (hq : Q.det ≠ 0) (A : SO Q) {c : K}
    (he : A.val.val = c • (1 : M3 K)) : A = 1 := by
  have hh : A.val.val.transpose*Q*A.val.val=Q ∧ A.val.val.det=1 := A.property
  rw [he, det_smul, Fintype.card_fin, det_one, mul_one, transpose_smul, transpose_one, smul_mul_assoc,
    one_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,←pow_two] at hh
  have hn : Q ≠ 0 := by rintro rfl; exact hq (det_zero ⟨0⟩)
  have ht : c^2=1 := by
    have ht' : (c^2-1) • Q = 0 := by rw [sub_smul, hh.1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp ht').resolve_right hn)
  have hk : c = 1 := by simpa only [show c^3=c^2*c from pow_succ c 2, ht, one_mul] using hh.2
  apply Subtype.ext
  apply Units.ext
  simpa only [hk, one_smul, Subgroup.coe_one, Units.val_one] using he

end
end ZilberPink.HalfTurns

/-!
## Incidence and relations among half-turns

The reverse-word relation alone need not imply dependence. For
example it holds for three mutually orthogonal axes. Nonorthogonality
of the first two axes removes this ambiguity
-/

namespace ZilberPink.HalfTurns
variable {K ι : Type} [Field K]
abbrev Vec (ι K : Type) := ι → K
abbrev Form (ι K : Type) [Field K] := Vec ι K →ₗ[K] Vec ι K →ₗ[K] K
variable (B : Form ι K) (a b c : Vec ι K)

def coeff (x : Vec ι K) : K := 2 * B a x / B a a
def spin (x : Vec ι K) : Vec ι K := (coeff B a x) • a - x

def Reverse : Prop :=
  ∀ x, spin B a (spin B b (spin B c x)) = spin B c (spin B b (spin B a x))

def Dependent : Prop :=
  ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u • a + v • b + w • c = 0

theorem spin_spin (h : B a a ≠ 0) (x : Vec ι K) : spin B a (spin B a x) = x := by
  ext i
  simp only [spin, coeff, map_sub, map_smul, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
  field_simp
  ring

theorem preserves (h : B a a ≠ 0) (hs : ∀ u v, B u v = B v u) (x y : Vec ι K) :
    B (spin B a x) (spin B a y) = B x y := by
  simp only [spin, coeff, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs x a]
  field_simp
  ring

theorem parallel (k : K) (hk : k ≠ 0) (h : B a a ≠ 0) (x : Vec ι K) :
    spin B (k • a) x = spin B a x := by
  ext i
  simp only [spin, coeff, map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
  field_simp

theorem reverse_of_plane (ha : B a a ≠ 0) (hb : B b b ≠ 0) (hc : B c c ≠ 0)
    (hs : ∀ u v, B u v = B v u) {u v : K} (he : c = u • a + v • b) : Reverse B a b c := by
  intro x
  ext i
  simp only [spin, coeff, map_sub, map_smul, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
  field_simp
  simp only [he, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs b a]
  ring

theorem reverse_of_dependent (ha : B a a ≠ 0) (hb : B b b ≠ 0) (hc : B c c ≠ 0)
    (hs : ∀ u v, B u v = B v u) (hd : Dependent a b c) : Reverse B a b c := by
  obtain ⟨u, v, w, hn, he⟩ := hd
  by_cases hw : w ≠ 0
  · apply reverse_of_plane B a b c ha hb hc hs (u := -u/w) (v := -v/w)
    ext i
    have hi := congrFun he i
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
    field_simp
    linear_combination hi
  have hw' := not_ne_iff.mp hw
  rw [hw', zero_smul, add_zero] at he
  have na : a ≠ 0 := by rintro rfl; exact ha (map_zero _)
  have nb : b ≠ 0 := by rintro rfl; exact hb (map_zero _)
  have hu : u ≠ 0 := by
    rintro rfl
    obtain hv := (hn.resolve_left (not_not_intro rfl)).resolve_right hw
    rw [zero_smul, zero_add] at he
    exact (smul_ne_zero hv nb) he
  have hv : v ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at he
    exact (smul_ne_zero hu na) he
  have he' : b = (-u/v) • a := by
    ext i
    have hi := congrFun he i
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
    field_simp
    linear_combination hi
  intro x
  rw [he', parallel B a _ (div_ne_zero (neg_ne_zero.mpr hu) hv) ha,
    parallel B a _ (div_ne_zero (neg_ne_zero.mpr hu) hv) ha, spin_spin B a ha, spin_spin B a ha]

variable [CharZero K]

theorem dependent_of_reverse (ha : B a a ≠ 0) (hb : B b b ≠ 0) (hc : B c c ≠ 0)
    (hab : B b a ≠ 0) (hnd : ∀ u, (∀ x, B u x = 0) → u = 0)
    (hr : Reverse B a b c) : Dependent a b c := by
  by_contra hn
  have hmid (x : Vec ι K) : coeff B b (spin B a x) - coeff B b (spin B c x) = 0 := by
    by_contra hj
    apply hn
    refine ⟨coeff B a (spin B b (spin B c x)) - coeff B a x,
      coeff B b (spin B a x) - coeff B b (spin B c x),
      coeff B c x - coeff B c (spin B b (spin B a x)), Or.inr (Or.inl hj), ?_⟩
    have ht := hr x
    unfold spin at ht ⊢
    ext i
    have hi := congrFun ht i
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  apply hn
  refine ⟨B b a * B c c, 0,-(B b c * B a a), Or.inl (mul_ne_zero hab hc), hnd _ fun x => ?_⟩
  have ht := hmid x
  simp only [spin, coeff, map_sub, map_smul, smul_eq_mul] at ht
  field_simp at ht
  simp only [zero_smul, add_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination ht/4

end ZilberPink.HalfTurns

namespace ZilberPink.HalfTurns
open Matrix
noncomputable section
variable {K : Type} [Field K]
abbrev V3 (K : Type) := Fin 3 → K
variable (Q : M3 K) (a : V3 K)

abbrev polar := Matrix.toBilin' Q
def negCovector := (-2 / polar Q a a) • Q.transpose.mulVec a
def turn := -(1 + vecMulVec a (negCovector Q a))

theorem covector_dot (x : V3 K) : negCovector Q a ⬝ᵥ x = -(coeff (polar Q) a x) := by
  rw [negCovector, smul_dotProduct, smul_eq_mul, mulVec_transpose,←dotProduct_mulVec,
    ←Matrix.toBilin'_apply']
  unfold coeff polar
  ring

theorem turn_apply (x : V3 K) : (turn Q a).mulVec x = spin (polar Q) a x := by
  rw [turn, neg_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, covector_dot]
  ext i
  simp [spin, smul_eq_mul, mul_comm, sub_eq_add_neg]

theorem turn_det (ha : polar Q a a ≠ 0) : (turn Q a).det = 1 := by
  rw [turn, det_neg, Fintype.card_fin, vecMulVec_eq (ι := Unit),
    det_one_add_replicateCol_mul_replicateRow, covector_dot, coeff, mul_div_cancel_right₀ _ ha]
  ring

theorem turn_sq (ha : polar Q a a ≠ 0) : turn Q a * turn Q a = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [←mulVec_mulVec, turn_apply, turn_apply, spin_spin _ _ ha, one_mulVec]

theorem turn_axis (ha : polar Q a a ≠ 0) : (turn Q a).mulVec a = a := by
  rw [turn_apply, spin, coeff, mul_div_cancel_right₀ _ ha, two_smul, add_sub_cancel_right]

theorem polar_transport (T : M3 K) (v w : V3 K) :
    polar (T.transpose * Q * T) v w = polar Q (T.mulVec v) (T.mulVec w) := by
  simp only [polar, Matrix.toBilin'_apply',←mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]

theorem polar_symm (hQ : Q.transpose = Q) (v w : V3 K) : polar Q v w = polar Q w v := by
  simp only [polar, Matrix.toBilin'_apply']
  rw [dotProduct_mulVec,←mulVec_transpose, hQ, dotProduct_comm]

theorem turn_preserves (ha : polar Q a a ≠ 0) (hQ : Q.transpose = Q) :
    (turn Q a).transpose * Q * turn Q a = Q := by
  apply Matrix.toBilin'.injective
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change polar _ v w = polar _ v w
  rw [polar_transport, turn_apply, turn_apply]
  exact preserves _ _ ha (polar_symm Q hQ) v w

theorem turn_commute (A : M3 K) (hor : A.transpose * Q * A = Q) (hf : A.mulVec a = a) :
    A * turn Q a = turn Q a * A := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  have hp := polar_transport Q A a v
  rw [hor, hf] at hp
  simp only [←mulVec_mulVec, turn_apply, spin, mulVec_sub, mulVec_smul, hf, coeff,←hp]

theorem recover_turn {A : M3 K} (hor : A.transpose * Q * A = Q) (hf : A.mulVec a = a)
    (ha : polar Q a a ≠ 0) (hi : A*A=1) (hn : (A + turn Q a).det ≠ 0) :
    A = turn Q a := by
  have he : (A-turn Q a)*(A+turn Q a) = 0 := by
    rw [sub_mul, mul_add, mul_add, turn_commute Q a A hor hf, hi, turn_sq _ _ ha, add_comm 1, sub_self]
  have h := congrArg (fun T => T*(A+turn Q a)⁻¹) he
  dsimp only at h
  rw [mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), mul_one, zero_mul] at h
  exact sub_eq_zero.mp h

def axis (A : M3 K) : V3 K := (2:K)⁻¹ • (a + A.mulVec a)

theorem preserves_axis (A : M3 K) (h : A*A=1) : A.mulVec (axis a A) = axis a A := by
  rw [axis, mulVec_smul, mulVec_add, mulVec_mulVec, h, one_mulVec, add_comm]

variable [CharZero K]

theorem axis_turn (ha : polar Q a a ≠ 0) : axis a (turn Q a) = a := by
  rw [axis, turn_axis _ _ ha,←two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

open Filter
open scoped Topology
variable [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K]

omit [CharZero K] [T2Space K] [ContinuousInv₀ K] in
theorem continuous_form : Continuous (fun v => polar Q v v) := by
  simp only [polar, Matrix.toBilin'_apply']
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

omit [CharZero K] [T2Space K] in
theorem continuous_turn (ha : polar Q a a ≠ 0) : ContinuousAt (turn Q) a := by
  have hc : ContinuousAt (negCovector Q) a :=
    (continuousAt_const.div (continuous_form Q).continuousAt ha).smul
      (continuous_const.matrix_mulVec continuous_id).continuousAt
  have h : Continuous (fun z : V3 K × V3 K => vecMulVec z.1 z.2) :=
    continuous_fst.matrix_vecMulVec continuous_snd
  exact (continuousAt_const.add (h.continuousAt.comp (continuousAt_id.prodMk hc))).neg

omit [CharZero K] [T2Space K] [ContinuousInv₀ K] in
theorem continuous_axis : Continuous (axis a) :=
  continuous_const.smul (continuous_const.add (continuous_id.matrix_mulVec continuous_const))

theorem nearby {I : Type} {l : Filter I} {A : I → M3 K} (ha : polar Q a a ≠ 0)
    (ht : Tendsto A l (𝓝 (turn Q a)))
    (he : ∀ᶠ i in l, (A i).transpose * Q * A i = Q ∧ A i * A i = 1) :
    Tendsto (fun i => axis a (A i)) l (𝓝 a) ∧
    ∀ᶠ i in l, polar Q (axis a (A i)) (axis a (A i)) ≠ 0 ∧ A i = turn Q (axis a (A i)) := by
  have hb : Tendsto (fun i => axis a (A i)) l (𝓝 a) := by
    simpa only [axis_turn Q a ha, Function.comp_def] using ((continuous_axis a).tendsto _).comp ht
  have hv := (continuous_form Q).continuousAt.tendsto.comp hb
  have hg := ht.add ((continuous_turn Q a ha).tendsto.comp hb)
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp hg
  have hn : (turn Q a + turn Q a).det ≠ 0 := by
    rw [←two_smul K, det_smul, turn_det _ _ ha, mul_one]
    exact pow_ne_zero _ two_ne_zero
  refine ⟨hb, ?_⟩
  filter_upwards [he, hv.eventually (eventually_ne_nhds ha), hd.eventually (eventually_ne_nhds hn)] with i hi hq ht'
  exact ⟨hq, recover_turn Q _ hi.1 (preserves_axis a _ hi.2) hq hi.2 ht'⟩

end
end ZilberPink.HalfTurns

namespace ZilberPink.HalfTurns
open Matrix Filter
open scoped Topology
noncomputable section
variable {K : Type} [Field K] (Q : M3 K)

theorem polar_nd (h : Q.det ≠ 0) (u : V3 K) (hu : ∀ x, polar Q u x = 0) : u = 0 := by
  ext i
  have hi := hu (Q⁻¹.mulVec (Pi.single i 1))
  rw [polar, Matrix.toBilin'_apply', mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec] at hi
  simpa using hi

theorem turn_reverse (a b c : V3 K) :
    Reverse (polar Q) a b c ↔ turn Q a * turn Q b * turn Q c = turn Q c * turn Q b * turn Q a := by
  rw [Matrix.ext_iff_mulVec]
  simp only [←mulVec_mulVec, turn_apply, Reverse]

variable [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K]
variable {I : Type} (l : Filter I)

structure Perturb (a : V3 K) (A : I → M3 K) : Prop where
  norm_ne : polar Q a a ≠ 0
  limit : Tendsto A l (𝓝 (turn Q a))
  invol : ∀ᶠ i in l, (A i).transpose * Q * A i = Q ∧ A i * A i = 1

variable {Q l} {a b c : V3 K} {A B C : I → M3 K}

theorem Perturb.incidence (ha : Perturb Q l a A) (hb : Perturb Q l b B) (hc : Perturb Q l c C)
    (hq : Q.det ≠ 0) (hd : polar Q b a ≠ 0)
    (hr : ∀ᶠ i in l, A i * B i * C i = C i * B i * A i) :
    ∀ᶠ i in l, Dependent (axis a (A i)) (axis b (B i)) (axis c (C i)) := by
  obtain ⟨u, hu⟩ := nearby Q a ha.norm_ne ha.limit ha.invol
  obtain ⟨v, hv⟩ := nearby Q b hb.norm_ne hb.limit hb.invol
  obtain ⟨_, hw⟩ := nearby Q c hc.norm_ne hc.limit hc.invol
  have hf : Continuous (fun z : V3 K × V3 K => polar Q z.1 z.2) := by
    simp only [polar, Matrix.toBilin'_apply']
    exact continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hg := (hf.tendsto (b, a)).comp (v.prodMk_nhds u)
  filter_upwards [hu, hv, hw, hg.eventually (eventually_ne_nhds hd), hr] with i h₁ h₂ h₃ h₄ he
  apply dependent_of_reverse _ _ _ _ h₁.1 h₂.1 h₃.1 h₄ (polar_nd Q hq)
  apply (turn_reverse ..).mpr
  rwa [←h₁.2,←h₂.2,←h₃.2]

end
end ZilberPink.HalfTurns
