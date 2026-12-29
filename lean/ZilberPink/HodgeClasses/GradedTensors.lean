import ZilberPink.HodgeClasses.CircleGroups
import ZilberPink.HodgeClasses.Components

/-!
# One graded tensor for a special subvariety

## A graded tensor with one component per ordinary degree

Discard zero vectors and scalars. Keep successive products of
the remaining vectors. Cancellation recovers the individual
stabilizers. The last degree is at most the sum of the input
degrees. No length bound is claimed.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix Set Plucker
noncomputable section
variable {r : ℕ}

namespace Primal

private def tensor (v u : Primal r) : Primal r :=
  ⟨v.1+u.1,fun i => v.2 (i ∘ Fin.castAdd u.1) * u.2 (i ∘ Fin.natAdd v.1)⟩

private theorem tensor_at (v u : Primal r) (i : Index r v.1) (j : Index r u.1) :
    (v.tensor u).vec (Fin.append i j) = v.vec i * u.vec j := by
  simp [tensor,vec,Function.comp_def]

private theorem action_tensor (T : Mat r) (v u : Primal r) (i : Index r v.1) (j : Index r u.1) :
    (power (v.1+u.1) T).mulVec (v.tensor u).vec (Fin.append i j) =
      (power v.1 T).mulVec v.vec i * (power u.1 T).mulVec u.vec j := by
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (Fin.appendEquiv v.1 u.1), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change power _ T (Fin.append i j) (Fin.append s t) * (v.tensor u).vec (Fin.append s t) = _
  rw [tensor_at, power, Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  exact mul_mul_mul_comm _ _ _ _

private theorem fixes_tensor {T : Mat r} {v : Primal r} (hn : v.vec ≠ 0)
    (hv : v.mixed.FixedBy T) (u : Primal r) :
    (v.tensor u).mixed.FixedBy T ↔ u.mixed.FixedBy T := by
  rw [mixed_fixed, mixed_fixed]
  have he := (mixed_fixed v T).mp hv
  change (power (v.1+u.1) T).mulVec (v.tensor u).vec = (v.tensor u).vec ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, v.vec i ≠ 0 := by
      by_contra! hh
      exact hn (funext hh)
    funext j
    apply mul_left_cancel₀ hi
    have hh := congrFun h (Fin.append i j)
    rwa [action_tensor,tensor_at,he] at hh
  · intro h
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendEquiv v.1 u.1).surjective k
    change _ = (v.tensor u).vec (Fin.append i j)
    exact (action_tensor T v u i j).trans (by rw [he,h,tensor_at])

/-- The coordinates of one element of the graded tensor algebra.
Missing degrees have zero coefficient. -/
def Graded (s : Finset (Primal r)) : Prop :=
  Set.InjOn (fun v : Primal r => v.1) (↑s)


private theorem unrestricted (v : Primal r) (h : ¬ (0 < v.1 ∧ v.vec ≠ 0)) (T : Mat r) :
    v.mixed.FixedBy T := by
  rw [mixed_fixed]
  by_cases hp : 0 < v.1
  · have he : v.vec = 0 := by
      by_contra hn
      exact h ⟨hp,hn⟩
    rw [he,mulVec_zero]
  · have hz : v.1 = 0 := by omega
    have e : power v.1 T = 1 := by
      rw [hz]
      ext i j
      rw [Subsingleton.elim i j,Matrix.one_apply_eq]
      simp [power]
    rw [e,one_mulVec]

private theorem tensor_ne {v u : Primal r} (hv : v.vec ≠ 0) (hu : u.vec ≠ 0) :
    (v.tensor u).vec ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  exact mul_ne_zero hi hj ((tensor_at v u i j).symm.trans (congrFun h (Fin.append i j)))

theorem exists_graded (s : Finset (Primal r)) :
    ∃ t : Finset (Primal r), Graded t ∧ (∀ v ∈ t, v.vec ≠ 0 ∧ v.1 ≤ ∑ u ∈ s, u.1) ∧
      (∀ T, FixedAll t T ↔ FixedAll s T) := by
  classical
  have hi (v : Primal r) (t : Finset (Primal r)) (T : Mat r) :
      FixedAll (insert v t) T ↔ v.mixed.FixedBy T ∧ FixedAll t T := by simp [FixedAll]
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp [Graded], by simp, fun _ => Iff.rfl⟩
  | @insert v s hv ih =>
    obtain ⟨t,ht,hn,he⟩ := ih
    rw [Finset.sum_insert hv]
    have hh (u : Primal r) (hu : u ∈ t) : u.vec ≠ 0 ∧ u.1 ≤ v.1 + ∑ z ∈ s, z.1 :=
      ⟨(hn u hu).1, (hn u hu).2.trans (Nat.le_add_left ..)⟩
    by_cases h : 0 < v.1 ∧ v.vec ≠ 0
    · by_cases hne : t.Nonempty
      · obtain ⟨u,hu,hm⟩ := t.exists_max_image (fun x => x.1) hne
        let y := u.tensor v
        have hl (x : Primal r) (hx : x ∈ t) : x.1 < y.1 :=
          (hm x hx).trans_lt (Nat.lt_add_of_pos_right h.1)
        refine ⟨insert y t,?_,?_,fun T => ?_⟩
        · intro i hi' j hj e
          change i.1 = j.1 at e
          rcases Finset.mem_insert.mp hi' with rfl | ha <;> rcases Finset.mem_insert.mp hj with rfl | hb
          · rfl
          · exact ((hl _ hb).ne' e).elim
          · exact ((hl _ ha).ne e).elim
          · exact ht ha hb e
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · refine ⟨tensor_ne (hn u hu).1 h.2, ?_⟩
            exact (add_comm u.1 v.1).le.trans (Nat.add_le_add_left (hn u hu).2 _)
          · exact hh x hx
        · rw [hi, hi, ← he]
          exact and_congr_left fun ha => fixes_tensor (hn u hu).1 (ha u hu) v
      · have ht' := Finset.not_nonempty_iff_eq_empty.mp hne
        subst t
        refine ⟨{v}, by simp [Graded],?_,fun T => ?_⟩
        · simpa using h.2
        · rw [hi,← he]
          simp [FixedAll]
    · exact ⟨t, ht, hh, fun T => by rw [hi,← he, and_iff_right (unrestricted v h T)]⟩

end Primal
end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Ordinary tensors in a padded tensor space

Use one row with no padding and one column consisting entirely
of padding. The inclusion intertwines every matrix action and
preserves the pairing induced by a rational form.
-/

namespace ZilberPink.Coordinates.HodgeClasses.Primal
open Plucker Matrix Set
noncomputable section

variable {r n : ℕ}

def address (i : Index r n) : Tensor.Word r n 1 := fun _ => (fun j => some (i j), fun _ => none)

private theorem address_injective : Function.Injective (address (r := r) (n := n)) := by
  intro i j h
  exact funext fun a => Option.some.inj (congrArg (fun s : Tensor.Word r n 1 => (s 0).1 a) h)

private def embed (u : Index r n → ℂ) : Tensor.Word r n 1 → ℂ := ∑ i, Pi.single (address i) (u i)

private theorem embed_at (u : Index r n → ℂ) (i : Index r n) : embed u (address i) = u i := by
  simp [embed, Pi.single_apply, address_injective.eq_iff]

private theorem embed_other (u : Index r n → ℂ) {s : Tensor.Word r n 1} (hs : s ∉ range address) :
    embed u s = 0 := by
  have he (i : Index r n) : s ≠ address i := fun h => hs ⟨i, h.symm⟩
  simp [embed, he]

private theorem embed_injective : Function.Injective (embed (r := r) (n := n)) := by
  intro u v h
  funext i
  simpa only [embed_at] using congrFun h (address i)

private theorem rho_at (T : Mat r) (i j : Index r n) :
    Tensor.rho n 1 T (address i) (address j) = power n T i j := by
  simp [Tensor.rho, power, Stack.block, Tensor.act, Tensor.pad, address]

private theorem rho_other (T : Mat r) {s : Tensor.Word r n 1} (hs : s ∉ range address) (j : Index r n) :
    Tensor.rho n 1 T s (address j) = 0 := by
  simp only [Tensor.rho, power, Fin.prod_univ_one, Stack.block, address, Tensor.act]
  split
  · rename_i hc
    by_contra h
    have hp (k : Fin n) : ∃ i, some i = (s 0).1 k := by
      have hk := Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ k)
      cases he : (s 0).1 k with
      | none => simp [Tensor.pad, he] at hk
      | some i => exact ⟨i, rfl⟩
    choose i hi using hp
    apply hs
    refine ⟨i, funext fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    exact Prod.ext (funext hi) hc.symm
  · rfl

private theorem embed_action (T : Mat r) (u : Index r n → ℂ) :
    (Tensor.rho n 1 T).mulVec (embed u) = embed ((power n T).mulVec u) := by
  funext s
  change dotProduct (Tensor.rho n 1 T s) (∑ i, Pi.single (address i) (u i)) = _
  simp only [dotProduct_sum, dotProduct_single]
  by_cases h : s ∈ range address
  · obtain ⟨i, rfl⟩ := h
    simp only [rho_at, embed_at, mulVec, dotProduct]
  simp only [rho_other _ h, zero_mul, Finset.sum_const_zero, embed_other _ h]

variable (v : Primal r)

def lift : Tensor.Word r v.1 1 → ℂ := embed v.vec

theorem lift_at (i : Index r v.1) : v.lift (address i) = v.vec i := embed_at _ _

theorem lift_injective :
    Function.Injective (β := Tensor.Word r n 1 → ℂ) (fun u : Index r n → ℤ => lift ⟨n, u⟩) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun (embed_injective h) i : (x i : ℂ) = (y i : ℂ))

theorem lift_ne_zero_iff : v.lift ≠ 0 ↔ v.vec ≠ 0 := by
  have hz : embed (0 : Index r v.1 → ℂ) = 0 := by simp [embed]
  rw [lift, ← hz, embed_injective.ne_iff]

theorem lift_integral : Tensor.IntegralVec v.lift := by
  intro s
  by_cases h : s ∈ range address
  · obtain ⟨i, rfl⟩ := h
    exact ⟨v.2 i, (v.lift_at i).symm⟩
  exact ⟨0, by rw [lift, embed_other _ h, Int.cast_zero]⟩

theorem lift_degree {s : Tensor.Word r v.1 1} (h : v.lift s ≠ 0) : Tensor.degree s = v.1 := by
  obtain ⟨i, rfl⟩ : s ∈ range address := by by_contra hn; exact h (embed_other _ hn)
  simp [Tensor.degree, address]

theorem lift_weight (w : ℤ) : Tensor.HomogeneousWeight w (w * v.1) v.lift :=
  fun _ h => by rw [v.lift_degree h]

theorem lift_fixed (T : Mat r) : v.mixed.FixedBy T ↔ (Tensor.rho v.1 1 T).mulVec v.lift = v.lift := by
  rw [mixed_fixed, lift, embed_action, embed_injective.eq_iff]

variable (Q : Matrix (Fin r) (Fin r) ℚ)

/-- Self-pairing in the ordinary tensor power. -/
def pair : ℂ := v.vec ⬝ᵥ (power v.1 (Q.map (algebraMap ℚ ℂ))).mulVec v.vec

theorem lift_pair : Tensor.pair v.1 1 Q v.lift v.lift = v.pair Q := by
  rw [lift, Tensor.pair, embed_action]
  nth_rw 1 [embed]
  simp only [sum_dotProduct, single_dotProduct, embed_at]
  rfl

theorem pair_integralForm : v.pair (HodgeTensors.integralForm Q) = (Q.den : ℂ)^v.1 * v.pair Q := by
  have he : power v.1 ((HodgeTensors.integralForm Q).map (algebraMap ℚ ℂ)) =
      (Q.den : ℂ)^v.1 • power v.1 (Q.map (algebraMap ℚ ℂ)) := by
    ext i j
    simp [power, HodgeTensors.integralForm, smul_eq_mul, Finset.prod_mul_distrib]
  rw [pair, he, smul_mulVec, dotProduct_smul, smul_eq_mul, pair]

theorem pair_integralForm_re :
    (v.pair (HodgeTensors.integralForm Q)).re = (Q.den : ℝ)^v.1 * (v.pair Q).re := by
  rw [pair_integralForm, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end
end ZilberPink.Coordinates.HodgeClasses.Primal

/-!
## Detection of the Hodge circle group by integral vectors

In any weight the action on a real invariant line is trivial on
the unit circle. This allows the bounded line detector to split
into fixed vectors in ordinary tensor powers with no dual factors.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Tensor
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

private theorem balanced_circle (hF : Polarized w a Q F) (D : LineDetector (circleGroup w a F)) :
    Balanced 0 (fun i => 2 * a i - w) F D.v := by
  let b := fun i => 2 * a i - w
  apply (circle_fixed_iff 0 b hF.basis D.v).mp
  let A := fun t => rho D.m D.k (torusOperator 0 b F t)
  refine circle_fixes_line A _ ?_ ?_ ?_ ?_ D.ne D.integral.real ?_
  · simp only [A, torusOperator_one 0 b F hF.basis, rho_one]
  · intro t u _ _ _ _
    simp only [A, torusOperator_mul 0 b F hF.basis, rho_mul]
  · intro i j
    exact (rho_torusOperator_continuousOn _ _ 0 b F i j).mono
      (fun t ht => (norm_one_iff_star_inv t).mpr ht)
  · intro t ht _
    simp only [A, b, circleOperator_eq w a F ht]
    exact rho_real _ _ (torusOperator_conj hF _)
  · intro t ht _
    have hm := torus_le_pointGroup 0 b F (torusOperator_mem 0 b F hF.basis ht)
    obtain ⟨_, c, _, hc⟩ := (D.detects _).mp hm
    exact ⟨c, hc⟩

def circleDegreeBound (w : ℤ) (a : Fin r → ℤ) : ℕ := degreeBound 0 (fun i => 2 * a i - w)

/-- Bound the number and degrees of primal vectors that cut out the
circle group inside GL. Neither bound uses the frame or form. -/
theorem finite_circle_stabilizer (hF : Polarized w a Q F) :
    ∃ s : Finset (Primal r), s.card ≤ cardinalBound (fun i => 2*a i-w) ∧
      (∀ v ∈ s, v.1 ≤ circleDegreeBound w a) ∧
      circleGroup w a F = {T | T.det ≠ 0 ∧ Primal.FixedAll s T} :=
  finite_primal_zero_of_balanced hF.basis (balanced_circle hF)

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Special subvarieties from one graded tensor

In each ordinary degree, test whether the Hodge circle fixes the
integral vector. Use one transport path for all the degrees.
For the full Hodge torus the equivalent test is to preserve
each of the nonzero lines separately.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

namespace Primal
open private norm_ratio exists_ratio from ZilberPink.HodgeClasses.CircleGroups

/-- All nonzero Hodge components in degree n have first and
second index equal to wn/2. This only tests the circle. -/
theorem circle_fixed_iff_indices (v : Primal r) (hF : F.det ≠ 0) :
    (∀ u : ℂ, ‖u‖ = 1 → v.mixed.FixedBy (torusOperator w a F u)) ↔
      ∀ i, (Plucker.power v.1 F⁻¹).mulVec v.vec i ≠ 0 → 2 * (∑ l, a (i l)) = w * v.1 := by
  let b := fun i => 2 * a i - w
  have he : (∀ u : ℂ, ‖u‖ = 1 → v.mixed.FixedBy (torusOperator w a F u)) ↔
      v.mixed.IsHodge 0 b F := by
    rw [v.mixed.isHodge_iff hF]
    constructor
    · rintro h T ⟨z,hz,ht⟩
      rw [(torusOperator_iff _ _ _ hF z T).mpr ht,show b = _ from rfl,circleOperator_eq w a F hz]
      exact h _ (norm_ratio hz)
    · intro h u hu
      obtain ⟨z,hz,rfl⟩ := exists_ratio hu
      rw [← circleOperator_eq w a F hz]
      exact h _ (torusOperator_mem _ _ _ hF hz)
  let X : Matrix (Index r v.1) (Index r 0) ℂ := v.mixed.matrix
  have ha (i : Index r v.1) (j : Index r 0) :
      (Plucker.power v.1 F⁻¹ * X * Plucker.power 0 F) i j = (Plucker.power v.1 F⁻¹).mulVec v.vec i := by
    have h0 : Plucker.power 0 F = 1 := by
      ext i j
      rw [Subsingleton.elim i j,Matrix.one_apply_eq]
      simp [Plucker.power]
    rw [h0,Matrix.mul_one]
    exact Finset.sum_congr rfl fun _ _ => congrArg _ (Rat.cast_intCast _)
  rw [he]
  change (∀ i j, (Plucker.power v.1 F⁻¹ * X * Plucker.power 0 F) i j ≠ 0 →
    (∑ l, b (i l)) = (∑ l, b (j l)) ∧ (0:ℤ) * v.1 = 0 * (0 : ℕ)) ↔ _
  simp only [ha,zero_mul,and_true,b,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.univ_eq_empty,Finset.sum_empty,
    Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,sub_eq_zero,mul_comm (v.1 : ℤ) w]
  exact ⟨fun h i => h i Fin.elim0, fun h i _ => h i⟩


/-- Each ordinary degree has its own scalar. A zero vector imposes
no restriction within GL. -/
def lineGroup (s : Finset (Primal r)) : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ ∀ v ∈ s, T ∈ PointSeparator.stabilizer v.lift}

private theorem rational_line (v : Primal r) : RationalGroup (PointSeparator.stabilizer v.lift) := by
  by_cases hn : v.lift = 0
  · have he : PointSeparator.stabilizer v.lift = {T | T.det ≠ 0} := by
      ext T
      refine ⟨And.left, fun h => ⟨h, 1, one_ne_zero, ?_⟩⟩
      rw [hn, Matrix.mulVec_zero, one_smul]
    rw [he]
    exact rational_GL
  exact PointSeparator.rational_stabilizer v.lift_integral hn

theorem rational_lineGroup (s : Finset (Primal r)) : RationalGroup (lineGroup s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [lineGroup] using (rational_GL (r := r))
  | @insert v s _ ih =>
    have he : lineGroup (insert v s) = PointSeparator.stabilizer v.lift ∩ lineGroup s := by
      ext T
      simp only [lineGroup, mem_setOf_eq, mem_inter_iff, Finset.forall_mem_insert, and_left_comm]
    rw [he]
    exact (rational_line v).inter ih

private theorem circle_fixed_iff_line (hF : Polarized w a Q F) (v : Primal r) :
    (∀ u : ℂ, ‖u‖ = 1 → v.mixed.FixedBy (torusOperator w a F u)) ↔
      hodgeTorus w a F ⊆ PointSeparator.stabilizer v.lift := by
  constructor
  · intro h
    have hb : Tensor.Balanced w a F v.lift := (Tensor.unit_circle_fixed_iff w a hF.basis v.lift).mp
      (fun u hu => (v.lift_fixed _).mp (h u hu))
    rintro T ⟨z, hz, ht⟩
    rw [(torusOperator_iff w a F hF.basis z T).mpr ht]
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    exact ⟨torus_invertible w a F hF.basis (torusOperator_mem w a F hF.basis hz),
      _, zpow_ne_zero _ hn, hb.torus_eigen hF.basis (v.lift_weight w) hz⟩
  intro h u hu
  apply (v.lift_fixed _).mpr
  by_cases hn : v.lift = 0
  · rw [hn, Matrix.mulVec_zero]
  have hb := (PointSeparator.detector v.lift_integral hn).balanced_of_torus hF h
  exact (Tensor.unit_circle_fixed_iff w a hF.basis v.lift).mpr hb u hu

theorem circle_fixed_iff_lines (hF : Polarized w a Q F) (s : Finset (Primal r)) :
    (∀ u : ℂ, ‖u‖ = 1 → FixedAll s (torusOperator w a F u)) ↔ hodgeTorus w a F ⊆ lineGroup s := by
  constructor
  · intro h T hT
    exact ⟨torus_invertible w a F hF.basis hT, fun v hv =>
      (circle_fixed_iff_line hF v).mp (fun u hu => h u hu v hv) hT⟩
  intro h u hu v hv
  exact (circle_fixed_iff_line hF v).mpr (fun _ hT => (h hT).2 v hv) u hu

end Primal

/-- Maximum total degree after packing the bounded detector. -/
def gradedBound (w : ℤ) (a : Fin r → ℤ) : ℕ :=
  cardinalBound (fun i => 2 * a i - w) * circleDegreeBound w a

theorem graded_circle_stabilizer (hF : Polarized w a Q F) :
    ∃ s : Finset (Primal r), Primal.Graded s ∧ (∀ v ∈ s, v.1 ≤ gradedBound w a) ∧
      circleGroup w a F = {T | T.det ≠ 0 ∧ Primal.FixedAll s T} := by
  obtain ⟨c, hc, hm, he⟩ := finite_circle_stabilizer hF
  obtain ⟨s, hs, hn, ht⟩ := Primal.exists_graded c
  refine ⟨s,hs,fun v hv => (hn v hv).2.trans ?_,?_⟩
  · calc
      ∑ u ∈ c, u.1 ≤ ∑ _ ∈ c, circleDegreeBound w a := Finset.sum_le_sum hm
      _ ≤ gradedBound w a := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, gradedBound]
        exact Nat.mul_le_mul_right _ hc
  · rw [he]
    ext T
    exact and_congr_right fun _ => (ht T).symm

variable {B : ModelObj} (V : Variation B.M r) (z : B.X)

/-- The Hodge locus of a family of integral ordinary tensors.
If the degrees are distinct, this is one graded tensor. -/
def primalLocus (s : Finset (Primal r)) : Set B.X :=
  {x | ∃ γ : Path (B.M.point x) (B.M.point z), ∀ u : ℂ, ‖u‖ = 1 →
    Primal.FixedAll s (torusOperator V.weight V.label (V.transportedFrame γ).val u)}

theorem primalLocus_eq (s : Finset (Primal r)) :
    primalLocus V z s = locus V z (Primal.lineGroup s) := by
  ext x
  exact exists_congr fun γ => Primal.circle_fixed_iff_lines (V.polarized_transportedFrame γ) s

theorem isClosed_primalLocus (s : Finset (Primal r)) : IsClosed (primalLocus V z s) := by
  rw [primalLocus_eq]
  exact isClosed_locus V z (Primal.rational_lineGroup s)

theorem primalComponents_special (s : Finset (Primal r)) :
    maximalMembers (inside (primalLocus V z s)) ⊆ V.pathSpecial := by
  rw [primalLocus_eq]
  exact component_special V z (Primal.rational_lineGroup s)

/-- Testing a tensor defining the circle group gives the locus of
the full point group at the same reference flag. -/
theorem primalLocus_of_stabilizer (hF : Polarized V.weight V.label (V.Q z) F)
    {s : Finset (Primal r)} (hs : circleGroup V.weight V.label F = {T | T.det ≠ 0 ∧ Primal.FixedAll s T}) :
    primalLocus V z s = locus V z (pointGroup V.weight V.label F) := by
  ext x
  refine exists_congr fun γ => ?_
  let D := (V.transportedFrame γ).val
  have hD := V.polarized_transportedFrame γ
  have hg := rational_circleGroup (w := V.weight) (a := V.label) hF.basis
  have hm : (∀ u : ℂ, ‖u‖ = 1 → Primal.FixedAll s (torusOperator V.weight V.label D u)) ↔
      circleGroup V.weight V.label D ⊆ circleGroup V.weight V.label F := by
    rw [circleGroup_le_iff hD.basis hg, hs]
    refine ⟨fun h u hu => ⟨?_, h u hu⟩, fun h u hu => (h u hu).2⟩
    exact torus_invertible _ _ _ hD.basis
      (torusOperator_mem _ _ _ hD.basis ((norm_one_iff_star_inv u).mp hu).1)
  exact (hm.trans (circleGroup_subset_iff hD hF)).trans
    ⟨fun h => (torus_le_pointGroup _ _ _).trans h, pointGroup_le _ _ _ (rational_pointGroup _ _ _ hF.basis)⟩

/-- In the chosen reference fiber one integral element of the
graded tensor algebra suffices. It may have several nonzero degrees. -/
theorem special_iff_primalComponent (Y : Subvariety B.X) :
    Y ∈ V.pathSpecial ↔ ∃ s : Finset (Primal r), Primal.Graded s ∧
      (∀ v ∈ s, v.1 ≤ gradedBound V.weight V.label) ∧
      Y ∈ maximalMembers (inside (primalLocus V z s)) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := V.exists_genericByPaths_smooth (Z := Y) B.smooth
    letI := B.M.pathConnected_points
    let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
    have hF := V.polarized_transportedFrame γ
    obtain ⟨s, hs, hd, he⟩ := graded_circle_stabilizer hF
    refine ⟨s, hs, hd, ?_⟩
    rw [primalLocus_of_stabilizer V z hF he]
    exact (special_iff_component_at_generic V z hx γ).mp h
  · rintro ⟨s, _, _, h⟩
    exact primalComponents_special V z s h

end
end ZilberPink.Coordinates.HodgeClasses
