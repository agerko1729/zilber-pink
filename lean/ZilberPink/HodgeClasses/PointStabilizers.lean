import ZilberPink.HodgeClasses.TensorSpaces
import ZilberPink.HodgeTensors.Slots
import Mathlib.Data.Matrix.Basis
import ZilberPink.AREndHodge
import ZilberPink.BKUDetectorFixed
import ZilberPink.PointBasisHeight

/-!
# Realizing point groups by bounded tensor degrees

## Powers of V and powers of End(V) as mixed tensors
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix Plucker
noncomputable section
variable {r n : ℕ}

def vector (v : Index r n → ℚ) : Mixed r := ⟨n, 0, fun i _ => v i⟩

theorem vector_fixed (v : Index r n → ℚ) (T : Mat r) :
    (vector v).FixedBy T ↔ (power n T).mulVec (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
  have ha : power 0 T = 1 := by
    ext i j
    have he : i = j := Subsingleton.elim _ _
    rw [he, Matrix.one_apply_eq]
    simp [power]
  let X : Matrix (Index r n) (Index r 0) ℂ := (vector v).matrix
  change power n T * X = X * power 0 T ↔ _
  rw [ha, Matrix.mul_one]
  exact ⟨fun h => funext fun i => congrFun (congrFun h i) Fin.elim0,
    fun h => Matrix.ext fun i _ => congrFun h i⟩

private def pairs (r n : ℕ) : Index r n × Index r n ≃ Index (r * r) n where
  toFun ij k := Segre.index (ij.1 k) (ij.2 k)
  invFun u := ⟨fun k => (finProdFinEquiv.symm (u k)).1, fun k => (finProdFinEquiv.symm (u k)).2⟩
  left_inv ij := by ext <;> simp [Segre.index]
  right_inv u := funext fun i => finProdFinEquiv.apply_symm_apply (u i)

def endTensor (v : Index (r * r) n → ℚ) : Mixed r :=
  ⟨n, n, fun i j => v (pairs r n (i,j))⟩

private def unpackPairs (v : Index (r * r) n → ℚ) : Matrix (Index r n) (Index r n) ℂ :=
  (endTensor v).matrix

private theorem pair_power (T : Mat r) (i j k l : Index r n) :
    power n (EndHodge.action T) (pairs r n (i,j)) (pairs r n (k,l)) =
      power n T i k * power n T⁻¹ l j := by
  change (∏ s, EndHodge.action T (Segre.index (i s) (j s)) (Segre.index (k s) (l s))) = _
  simp only [EndHodge.action_index, Finset.prod_mul_distrib, power]

private theorem conjugation (v : Index (r * r) n → ℚ) (T : Mat r) (i j : Index r n) :
    (power n (EndHodge.action T)).mulVec (fun k => (v k : ℂ)) (pairs r n (i,j)) =
      (power n T * (unpackPairs v * power n T⁻¹)) i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (pairs r n), Fintype.sum_prod_type]
  simp only [pair_power, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact (mul_right_comm _ _ _).trans (mul_assoc _ _ _)

theorem endTensor_fixed (v : Index (r * r) n → ℚ) (T : Mat r) (hT : T.det ≠ 0) :
    (endTensor v).FixedBy T ↔
      (power n (EndHodge.action T)).mulVec (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
  change power n T * unpackPairs v = unpackPairs v * power n T ↔ _
  have hu := isUnit_iff_ne_zero.mpr hT
  constructor
  · intro h
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := (pairs r n).surjective k
    rw [conjugation]
    change (power n T * (unpackPairs v * power n T⁻¹)) i j = unpackPairs v i j
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← power_mul, T.mul_nonsing_inv hu,
      power_one, Matrix.mul_one]
  · intro h
    have he : power n T * (unpackPairs v * power n T⁻¹) = unpackPairs v := by
      ext i j
      exact (conjugation v T i j).symm.trans (congrFun h _)
    calc
      power n T * unpackPairs v = (power n T * (unpackPairs v * power n T⁻¹)) * power n T := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← power_mul, T.nonsing_inv_mul hu, power_one,
          Matrix.mul_one]
      _ = unpackPairs v * power n T := by rw [he]

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Ordinary tensor components of padded words

Fix the column letters and the positions of the padding in the rows.
Varying the remaining row letters gives one copy of an ordinary tensor
power, including the trivial power if every row letter is padding.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Tensor HodgeTensors Matrix
open private HodgeTensors.rho_eq HodgeTensors.onWords_apply from ZilberPink.HodgeTensors.Slots
noncomputable section

variable {r m k : ℕ}
local notation "W" => Word r m k
local notation "P" => Fin k × Fin m

private abbrev Active (s : W) := {p : P // letter s p ≠ none}

private abbrev order (s : W) := Fintype.card (Active s)

private def number (s : W) : Active s ≃ Fin (order s) := Fintype.equivFin _

private def fill (s : W) (x : Fin (order s) → Fin r) : W := fun a =>
  (fun b => if h : letter s (a, b) ≠ none then some (x (number s ⟨(a, b), h⟩)) else none,
    (s a).2)

private theorem filled (s : W) (x : Fin (order s) → Fin r) (p : Active s) :
    letter (fill s x) p.val = some (x (number s p)) :=
  dif_pos p.property

private theorem empty (s : W) (x : Fin (order s) → Fin r) {p : P} (hp : letter s p = none) :
    letter (fill s x) p = none :=
  dif_neg (not_not.mpr hp)

private theorem fill_injective (s : W) : Function.Injective (fill s) := by
  intro x y h
  funext i
  obtain ⟨p, rfl⟩ := (number s).surjective i
  exact Option.some.inj ((filled s x p).symm.trans (by rw [h, filled]))

private theorem in_range (s t : W) (hc : ∀ a, (s a).2 = (t a).2)
    (hp : ∀ p, letter s p = none ↔ letter t p = none) : t ∈ Set.range (fill s) := by
  have ht (p : Active s) : ∃ j, letter t p.val = some j := by
    cases h : letter t p.val with
    | none => exact (p.property ((hp _).mpr h)).elim
    | some j => exact ⟨j, rfl⟩
  choose x hx using ht
  refine ⟨x ∘ (number s).symm, funext fun a => Prod.ext ?_ (hc a)⟩
  funext b
  change letter (fill _ _) (a, b) = letter t (a, b)
  by_cases h : letter s (a, b) = none
  · rw [empty s _ h, (hp _).mp h]
  let p : Active s := ⟨(a, b), h⟩
  change letter (fill _ _) p.val = letter t p.val
  rw [filled, Function.comp_apply, Equiv.symm_apply_apply, hx]

private theorem outside (s t : W) (T : Mat r) (x : Fin (order s) → Fin r)
    (ht : t ∉ Set.range (fill s)) : rho m k T (fill s x) t = 0 := by
  rw [HodgeTensors.rho_eq, HodgeTensors.onWords_apply]
  split
  · rename_i hc
    by_contra h
    apply ht
    refine in_range s t hc fun p => ?_
    have he : pad T (letter (fill s x) p) (letter t p) ≠ 0 :=
      fun hz => h (Finset.prod_eq_zero (Finset.mem_univ p) hz)
    by_cases hp : letter s p = none
    · rw [empty s _ hp] at he
      cases hq : letter t p <;> simp_all [pad]
    have hf := filled s x ⟨p, hp⟩
    rw [hf] at he
    exact iff_of_false hp (fun hq => he (by rw [hq]; rfl))
  · rfl

private theorem inside (s : W) (T : Mat r) (x y : Fin (order s) → Fin r) :
    rho m k T (fill s x) (fill s y) = Plucker.power (order s) T x y := by
  have hc : ∀ a, (fill s x a).2 = (fill s y a).2 := fun _ => rfl
  rw [HodgeTensors.rho_eq, HodgeTensors.onWords_apply, if_pos hc]
  let f := fun p => pad T (letter (fill s x) p) (letter (fill s y) p)
  change (∏ p, f p) = _
  have h (p : {p : P // ¬ letter s p ≠ none}) : f p.val = 1 := by
    simp only [f, empty s _ (not_not.mp p.property), pad]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun p => letter s p ≠ none) f,
    Finset.prod_eq_one (fun p _ => h p), mul_one]
  have ha (p : Active s) : f p.val = T (x (number s p)) (y (number s p)) := by
    simp only [f, filled, pad]
  simp_rw [ha]
  exact (number s).prod_comp (fun i => T (x i) (y i))

/-- Restriction to these ordinary tensor components covers every coordinate
and commutes with the action of every matrix, including singular ones. -/
theorem ordinary_components (r m k : ℕ) :
    ∃ (n : Word r m k → ℕ) (L : ∀ s, (Fin (n s) → Fin r) → Word r m k),
      (∀ s, n s ≤ m * k) ∧ (∀ s, s ∈ Set.range (L s)) ∧
      ∀ (T : Mat r) (v : Word r m k → ℂ) s,
        (rho m k T).mulVec v ∘ L s = (Plucker.power (n s) T).mulVec (v ∘ L s) := by
  refine ⟨order, fill, ?_, fun s => in_range s s (fun _ => rfl) (fun _ => Iff.rfl), ?_⟩
  · intro s
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
      Fintype.card_subtype_le (fun p => letter s p ≠ none)
  intro T v s
  funext x
  change (∑ t, rho m k T (fill s x) t * v t) = ∑ y, Plucker.power (order s) T x y * v (fill s y)
  let S := Finset.univ.image (fill s)
  have hz (t) (ht : t ∉ S) : rho m k T (fill s x) t * v t = 0 := by
    rw [outside s t T x (fun ⟨y, hy⟩ => ht (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => hz t ht),
    show S = Finset.univ.image (fill s) from rfl, Finset.sum_image (fill_injective s).injOn]
  simp only [inside]

end
end ZilberPink.Coordinates.HodgeClasses

/-!
## Recovering the point group from its action on endomorphisms

In nonzero weight the split Hodge torus contains all nonzero scalars.
They form the kernel of conjugation on the endomorphism space.
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Matrix EndHodge
variable {r : ℕ}

/-- In nonzero weight the diagonal parameter of the split torus
gives every nonzero scalar over the complex numbers. -/
theorem scalar_mem_pointGroup {w : ℤ} (hw : w ≠ 0) {a : Fin r → ℤ} {F : Mat r}
    (hF : F.det ≠ 0) {c : ℂ} (hc : c ≠ 0) : c • (1 : Mat r) ∈ pointGroup w a F := by
  let z := Complex.exp (Complex.log c / (w : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have he : z ^ w = c := by
    unfold z
    rw [← Complex.exp_int_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hw), Complex.exp_log hc]
  have hh (i : Fin r) : z ^ a i * z ^ (w - a i) = c := by
    rw [← zpow_add₀ hz, show a i + (w - a i) = w by omega, he]
  apply splitTorus_le_pointGroup w a F hF
  refine ⟨z, z, hz, hz, ?_⟩
  simp only [splitOperator, hh, ← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    F.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hF)]

private theorem scalar_of_action_one {T : Mat r} (hT : T.det ≠ 0) (h : action T = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ T = c • 1 := by
  by_cases hr : r = 0
  · subst r
    exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  have hn : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  have he (X : Mat r) : Commute X T := by
    have hh : T * X * T⁻¹ = X := by
      have ht := congrArg (fun A : Mat (r * r) => unpack (A.mulVec (pack X))) h
      simpa only [action, unpack_mulVec, unpack_pack, one_mulVec] using ht
    change X * T = T * X
    calc
      _ = (T * X * T⁻¹) * T := by rw [hh]
      _ = T * X := by rw [mul_assoc, T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hT), mul_one]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (fun i j _ => he (single i j 1))
  rw [Matrix.scalar_apply, ← smul_one_eq_diagonal] at hc
  refine ⟨c, ?_, hc.symm⟩
  intro hz
  rw [← hc, hz, zero_smul, Matrix.det_zero hn] at hT
  exact hT rfl

/-- In nonzero weight, an invertible matrix belongs to the point group
as soon as its conjugation action belongs to the weight-zero point group
on endomorphisms. No polarization hypothesis is needed. -/
theorem mem_of_action {w : ℤ} (hw : w ≠ 0) {a : Fin r → ℤ} {F T : Mat r}
    (hF : F.det ≠ 0) (hT : T.det ≠ 0)
    (hm : EndHodge.action T ∈ pointGroup 0 (EndHodge.label a) (EndHodge.action F)) :
    T ∈ pointGroup w a F := by
  rw [← EndHodge.image_pointGroup w a hF] at hm
  obtain ⟨U, hu, he⟩ := hm
  let G := rational_pointGroup w a F hF
  obtain ⟨V, hv, huv, hvu⟩ := G.inverse_mem U hu
  have hd : (T * V).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT (G.det_ne hv)
  have ha : action (T * V) = 1 := by rw [action_mul, ← he, ← action_mul, huv, action_one]
  obtain ⟨c, hc, ht⟩ := scalar_of_action_one hd ha
  have h : T * V ∈ pointGroup w a F := ht.symm ▸ scalar_mem_pointGroup hw hF hc
  simpa only [mul_assoc, hvu, mul_one] using G.mul_mem _ h _ hu

end ZilberPink.Coordinates.HodgeClasses

/-!
## Pointwise stabilizers in bounded ordinary tensor degrees

In weight zero split the integral line detector into its ordinary
components. In other weights apply this construction to End(V).
-/

namespace ZilberPink.Coordinates.HodgeClasses
open Set Matrix Plucker
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
  {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

abbrev Primal (r : ℕ) := Σ n, Index r n → ℤ

private def fixes (T : Mat r) (x : Primal r) : Prop :=
  (power x.1 T).mulVec (fun i => (x.2 i : ℂ)) = fun i => (x.2 i : ℂ)

private def degrees (a : Fin r → ℤ) : ℕ :=
  let b := Tensor.basisFormats r (MatrixWords.characterDegree 0 a)
  b.1 * b.2

def cardinalBound (a : Fin r → ℤ) : ℕ :=
  let b := Tensor.basisFormats r (MatrixWords.characterDegree 0 a)
  (Finset.range (b.2+1)).sup (fun k => Fintype.card (Tensor.Word r b.1 k))

private theorem zero_detector (hF : F.det ≠ 0)
    (hb : ∀ D : Tensor.LineDetector (pointGroup 0 a F), Tensor.Balanced 0 a F D.v) :
    ∃ s : Finset (Primal r), s.card ≤ cardinalBound a ∧ (∀ x ∈ s, x.1 ≤ degrees a) ∧
      ∀ T : Mat r, T ∈ pointGroup 0 a F ↔ T.det ≠ 0 ∧ ∀ x ∈ s, fixes T x := by
  classical
  obtain ⟨D, hm, hk⟩ := Tensor.exists_detector_in_basisFormats (w := 0) (a := a) hF
  have hv : D.v ∈ Tensor.hodgeVectors 0 a F D.m D.k 0 :=
    ⟨D.integral, hb D, fun _ _ => zero_mul _⟩
  have hf := ((Tensor.BKUDetector.hodge_iff_fixed hF D.v).mp hv).2
  obtain ⟨n,L,hn,hL,he⟩ := ordinary_components r D.m D.k
  choose u hu using D.integral
  let c : Tensor.Word r D.m D.k → Primal r := fun i => ⟨n i, u ∘ L i⟩
  have eqv (T : Mat r) (i : Tensor.Word r D.m D.k) : fixes T (c i) ↔
      (Tensor.rho D.m D.k T).mulVec D.v ∘ L i = D.v ∘ L i := by
    rw [he]
    simp only [fixes, c, Function.comp_def, hu]
  refine ⟨Finset.univ.image c, ?_, ?_, fun T => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, hm]
    let b := Tensor.basisFormats r (MatrixWords.characterDegree 0 a)
    exact Finset.le_sup (f := fun k => Fintype.card (Tensor.Word r b.1 k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hn i).trans (Nat.mul_le_mul hm.le hk)
  constructor
  · intro h
    refine ⟨(D.detects T).mp h |>.1, ?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    apply (eqv T i).mpr
    rw [hf T h]
  · rintro ⟨ht, h⟩
    refine (D.detects T).mpr ⟨ht,1,one_ne_zero,?_⟩
    rw [one_smul]
    funext i
    obtain ⟨j,hj⟩ := hL i
    have e := (eqv T i).mp (h (c i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
    simpa only [Function.comp_apply, hj] using congrFun e j

/-- The choice of degree cutoff uses only the Hodge indices and weight. -/
def degreeBound (w : ℤ) (a : Fin r → ℤ) : ℕ :=
  if w = 0 then degrees a else degrees (EndHodge.label a)

def Mixed.Integral (x : Mixed r) : Prop :=
  ∀ i j, ∃ b : ℤ, (b : ℚ) = x.coeff i j

/-- At nonzero weight use equal numbers of primal and dual factors.
At weight zero primal factors alone suffice. -/
def Mixed.InFormat (x : Mixed r) (w : ℤ) (a : Fin r → ℤ) : Prop :=
  x.Integral ∧ x.p ≤ degreeBound w a ∧ x.q = if w = 0 then 0 else x.p

def Primal.vec (x : Primal r) : Index r x.1 → ℂ := fun i => (x.2 i : ℂ)
def Primal.mixed (x : Primal r) : Mixed r := vector fun i => (x.2 i : ℚ)
private def paired (x : Primal (r * r)) : Mixed r := endTensor fun i => (x.2 i : ℚ)

private theorem pure_fixed (x : Primal r) (T : Mat r) : (Primal.mixed x).FixedBy T ↔ fixes T x := by
  simp only [Primal.mixed, vector_fixed, Rat.cast_intCast, fixes]

private theorem paired_fixed (x : Primal (r * r)) (T : Mat r) (hT : T.det ≠ 0) :
    (paired x).FixedBy T ↔ fixes (EndHodge.action T) x := by
  simp only [paired, endTensor_fixed _ T hT, Rat.cast_intCast, fixes]

theorem Primal.mixed_fixed (x : Primal r) (T : Mat r) :
    x.mixed.FixedBy T ↔ (power x.1 T).mulVec x.vec = x.vec := pure_fixed x T

def Primal.FixedAll (s : Finset (Primal r)) (T : Mat r) : Prop :=
  ∀ v ∈ s, v.mixed.FixedBy T

theorem finite_primal_zero_of_balanced (hF : F.det ≠ 0)
    (hb : ∀ D : Tensor.LineDetector (pointGroup 0 a F), Tensor.Balanced 0 a F D.v) :
    ∃ s : Finset (Primal r), s.card ≤ cardinalBound a ∧ (∀ x ∈ s, x.1 ≤ degreeBound 0 a) ∧
      pointGroup 0 a F = {T | T.det ≠ 0 ∧ Primal.FixedAll s T} := by
  obtain ⟨s,hc,hs,he⟩ := zero_detector hF hb
  refine ⟨s,hc,hs,?_⟩
  ext T
  simpa only [Set.mem_setOf_eq,Primal.FixedAll,pure_fixed] using he T

theorem finite_stabilizer_zero_of_balanced (hF : F.det ≠ 0)
    (hb : ∀ D : Tensor.LineDetector (pointGroup 0 a F), Tensor.Balanced 0 a F D.v) :
    ∃ c : Finset (Mixed r), (∀ x ∈ c, x.InFormat 0 a) ∧
      pointGroup 0 a F = Mixed.stabilizer (↑c) := by
  classical
  obtain ⟨s,_,hs,he⟩ := zero_detector hF hb
  refine ⟨s.image Primal.mixed, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨fun i _ => ⟨x.2 i,rfl⟩, ?_, ?_⟩
    · simpa only [degreeBound, if_true, Primal.mixed, vector] using hs x hx
    · rfl
  · ext T
    rw [he]
    simp only [Mixed.stabilizer, Set.mem_setOf_eq, Finset.mem_coe, Finset.forall_mem_image,
      pure_fixed]

/-- One finite family of integral mixed tensors realizes the full
point group as a pointwise stabilizer in GL. -/
theorem finite_stabilizer (hF : Polarized w a Q F) :
    ∃ c : Finset (Mixed r), (∀ x ∈ c, x.InFormat w a) ∧
      pointGroup w a F = Mixed.stabilizer (↑c) := by
  classical
  by_cases hw : w = 0
  · subst w
    exact finite_stabilizer_zero_of_balanced hF.basis
      (fun D => D.balanced_of_torus hF (torus_le_pointGroup _ _ _))
  · obtain ⟨s,_,hs,he⟩ := zero_detector (EndHodge.action_det_ne hF.basis)
      (fun D => D.balanced_of_torus (EndHodge.polarized hF) (torus_le_pointGroup _ _ _))
    refine ⟨s.image paired, ?_, ?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      refine ⟨fun i j => ⟨_,rfl⟩, ?_, ?_⟩
      · simpa only [degreeBound, if_neg hw, paired, endTensor] using hs x hx
      · rw [if_neg hw]; rfl
    · ext T
      simp only [Mixed.stabilizer, Set.mem_setOf_eq, Finset.mem_coe, Finset.forall_mem_image]
      constructor
      · intro hm
        have hT := (rational_pointGroup _ _ _ hF.basis).det_ne hm
        have ht : EndHodge.action T ∈ pointGroup 0 (EndHodge.label a) (EndHodge.action F) := by
          rw [← EndHodge.image_pointGroup w a hF.basis]
          exact ⟨T,hm,rfl⟩
        exact ⟨hT,fun x hx => (paired_fixed x T hT).mpr (((he _).mp ht).2 x hx)⟩
      · rintro ⟨hT,ht⟩
        exact mem_of_action hw hF.basis hT ((he _).mpr
          ⟨EndHodge.action_det_ne hT,fun x hx => (paired_fixed x T hT).mp (ht hx)⟩)

end
end ZilberPink.Coordinates.HodgeClasses
