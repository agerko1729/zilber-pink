import ZilberPink.Spectrum.Local.Envelope
import ZilberPink.Spectrum.Local.Cost

/-!
# From weighted costs to local prices

Coordinate extraction and projection give inequalities that persist after
multiplication by any tensor. Characters inherit these inequalities.
-/

namespace ZilberPink.Spectrum.Local
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def MaskBound (F : LocalNorm ι K) : Prop :=
  ∀ (A : Raw ι K) i b, F.norm (mask A i b) ≤ F.norm A

theorem frobenius_mask (a : AbsoluteValue K ℝ) : MaskBound (ι := ι) (.frobenius a) := by
  intro A i b
  apply Real.sqrt_le_sqrt
  change (∑ x : A.Index, a (if b (x i) then A.val x else 0)^2) ≤ ∑ x, a (A.val x)^2
  exact Finset.sum_le_sum fun x _ => by split <;> simp

theorem archimedean_mask (σ : K →+* ℂ) : MaskBound (ι := ι) (.archimedean σ) :=
  frobenius_mask (NumberField.place σ)

theorem maximum_mask (a : AbsoluteValue K ℝ) : MaskBound (ι := ι) (.maximum a) := by
  intro A i b
  refine LocalNorm.maximum_le a _ ((LocalNorm.maximum a).nonneg A) fun x => ?_
  change a (if b (x i) then A.val x else 0) ≤ _
  split
  · exact (LocalNorm.maximum a).entry_le A x
  rw [a.map_zero]
  exact (LocalNorm.maximum a).nonneg A

private theorem mask_restr (A : Raw ι K) (i : ι) (b : A.site i → Bool) : (mask A i b).Restr A := by
  classical
  let V : ∀ j, A.site j → K := Function.update (fun _ _ => 1) i (fun z => if b z then 1 else 0)
  have he (x : A.Index) (j : ι) :
      V j (x j) = if j = i then (if b (x i) then 1 else 0) else 1 := by
    rcases eq_or_ne j i with rfl | h <;> simp [V, *]
  refine ⟨fun j x y => V j x * if y = x then 1 else 0, fun x => ?_⟩
  change A.Index at x
  change (if b (x i) then A.val x else 0) =
    ∑ y : A.Index, (∏ j, V j (x j) * (if y j = x j then 1 else 0)) * A.val y
  simp_rw [Finset.prod_mul_distrib, he]
  simp [Fintype.prod_boole, ← funext_iff]

variable [Nonempty ι] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
  (F : LocalNorm ι K) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
include hf hq hq'

private theorem r_mask (hF : MaskBound F) (A : Raw ι K) (i : ι) (b : A.site i → Bool) :
    r (cost f F q) (mask A i b) ≤ r (cost f F q) A := by
  let L : (A.Index → K) →+ (A.Index → K) :=
    { toFun := fun u x => if b (x i) then u x else 0
      map_zero' := funext fun x => by simp
      map_add' := fun u v => funext fun x => by simp only [Pi.add_apply]; split <;> simp }
  have h := r_restr_le f hf F hq hq' A (mask A i b) L rfl zero_le_one
    (fun u => mask_restr {A with val := u} i b)
    (fun u => (hF {A with val := u} i b).trans_eq (one_mul _).symm)
  simpa only [Real.one_rpow,one_mul] using h

variable (g : Character (r (cost f F q)))

private theorem character_lower (A : Raw ι K) (x : A.Index) : F.a (A.val x)^q ≤ g.eval A := by
  have h := valid_weighted f hf F hq hq'
  by_cases hx : A.val x = 0
  · rw [hx,F.a.map_zero,Real.zero_rpow hq.ne']
    exact (g.bounds h A).1
  have hu := Real.rpow_pos_of_pos (F.a.pos hx) q
  have hl := g.inherits h (A := .one) (B := A) (inv_nonneg.mpr hu.le) fun X => by
    rw [h.relabel (Raw.Relabel.times_one X),le_inv_mul_iff₀ hu]
    have he : (fun z : X.Index => (X.times A).val (fun i => (z i,x i))) =
        (fun z => A.val x * X.val z) := funext fun _ => mul_comm _ _
    have hr := r_extract f hf F hq hq' X A (X.times A).val x
    rwa [he,r_scale f hf F hq hq'] at hr
  rwa [g.one,le_inv_mul_iff₀ hu,mul_one] at hl

private theorem character_scale (A : Raw ι K) (c : K) :
    g.eval {A with val := fun x => c*A.val x} = F.a c ^ q * g.eval A := by
  have h := valid_weighted f hf F hq hq'
  let O : Raw ι K := .one
  let B := {O with val := fun x => c * O.val x}
  have hB : g.eval B = F.a c ^ q := by
    refine le_antisymm ((g.bounds h B).2.trans_eq ?_) ?_
    · rw [show B = {O with val := fun x => c * O.val x} from rfl,
        r_scale f hf F hq hq',h.one,mul_one]
    have hl := character_lower f hf F hq hq' g B (fun _ => ())
    change F.a (c * 1)^q ≤ _ at hl
    rwa [mul_one] at hl
  have he : (A.times B).Relabel {A with val := fun x => c*A.val x} :=
    ⟨fun i => Equiv.prodUnique (A.site i) Unit,fun _ => (congrArg (_ * ·) (mul_one c)).trans (mul_comm _ _)⟩
  rw [← g.relabel h he,g.times,hB,mul_comm]

open private eval_nonneg from ZilberPink.Spectrum.Local.Cost in
/-- Every character of the envelope of the weighted cost defines a price. -/
def weightedPrice (hF : MaskBound F) : Price F q where
  val := g.eval
  nonneg A := (g.bounds (valid_weighted f hf F hq hq') A).1
  lower := character_lower f hf F hq hq' g
  upper A := by
    refine ((g.bounds (valid_weighted f hf F hq hq') A).2.trans (r_le _ (cost_nonneg f hf F q))).trans ?_
    have hs := hf _ _ (Tensor.restricts.mpr A.restr_diagonal)
    rw [Tensor.diagonal,map_natCast] at hs
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (eval_nonneg f hf A) hs (sub_nonneg.mpr hq'))
      (Real.rpow_nonneg (F.nonneg A) q)
  one := g.one
  relabel := g.relabel (valid_weighted f hf F hq hq')
  times := g.times
  scale := character_scale f hf F hq hq' g
  add := g.add (valid_weighted f hf F hq hq')
  project A i b := by
    have h := valid_weighted f hf F hq hq'
    have hl := g.inherits h (A := mask A i b) (B := A) zero_le_one fun X => by
      have he : (X.times (mask A i b)).Relabel (mask (X.times A) i (fun y => b y.2)) := by
        refine ⟨fun _ => Equiv.refl _,fun x => ?_⟩
        simp only [mask,Raw.times,mul_ite,mul_zero]
        rfl
      rw [h.relabel he,one_mul]
      exact r_mask f hf F hq hq' hF _ _ _
    simpa only [one_mul] using hl

end
end ZilberPink.Spectrum.Local

/-!
## Extracting entries and extending by zero

Both operations have norm at most one at every place.
Their bounds persist in a product with an arbitrary array.
-/

namespace ZilberPink.Spectrum.Local
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def indices (A B : Raw ι K) (e : ∀ i, A.site i ↪ B.site i) : A.Index ↪ B.Index :=
  ⟨fun x i => e i (x i), fun _ _ h => funext fun i => (e i).injective (congrFun h i)⟩

def Supported (A B : Raw ι K) (e : ∀ i, A.site i ↪ B.site i) :=
  ∀ x, B.val x ≠ 0 → ∃ y, indices A B e y = x

structure Extracts (F : LocalNorm ι K) : Prop where
  le : ∀ (A B : Raw ι K) (e : ∀ i, A.site i ↪ B.site i),
    (∀ x, A.val x = B.val (indices A B e x)) → F.norm A ≤ F.norm B
  ge : ∀ (A B : Raw ι K) (e : ∀ i, A.site i ↪ B.site i),
    (∀ x, A.val x = B.val (indices A B e x)) → Supported A B e → F.norm B ≤ F.norm A

theorem extracts_max (v : AbsoluteValue K ℝ) : Extracts (ι := ι) (LocalNorm.maximum v) := by
  let F : LocalNorm ι K := LocalNorm.maximum v
  refine ⟨fun A B e h => LocalNorm.maximum_le _ _ (F.nonneg B) fun x => ?_,
    fun A B e h hs => LocalNorm.maximum_le _ _ (F.nonneg A) fun x => ?_⟩
  · rw [h]
    exact F.entry_le _ _
  by_cases hx : B.val x = 0
  · rw [hx, v.map_zero]; exact F.nonneg _
  obtain ⟨y,rfl⟩ := hs _ hx
  rw [← h]
  exact F.entry_le _ _

theorem extracts_arch (σ : K →+* ℂ) : Extracts (ι := ι) (LocalNorm.archimedean σ) := by
  classical
  let g (A : Raw ι K) (x : A.Index) := ‖σ (A.val x)‖^2
  have he (A B : Raw ι K) (e : ∀ i, A.site i ↪ B.site i)
      (h : ∀ x, A.val x = B.val (indices A B e x)) :
      ∑ x, g A x = ∑ y ∈ Finset.univ.map (indices A B e), g B y := by
    rw [Finset.sum_map]
    simp only [g, h]
  constructor
  · intro A B e h
    rw [LocalNorm.archimedean_norm, LocalNorm.archimedean_norm]
    apply Real.sqrt_le_sqrt
    change ∑ x, g A x ≤ ∑ y, g B y
    rw [he _ _ _ h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  intro A B e h hs
  rw [LocalNorm.archimedean_norm, LocalNorm.archimedean_norm]
  apply Real.sqrt_le_sqrt
  change ∑ y, g B y ≤ ∑ x, g A x
  rw [he _ _ _ h]
  apply le_of_eq
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_cases hh : B.val y = 0
  · simp [g, hh]
  obtain ⟨x,hx⟩ := hs y hh
  exact (hy (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, hx⟩)).elim

variable (A B : Raw ι K) (e : ∀ i, A.site i ↪ B.site i)

open Classical in
private def pad : (A.Index → K) →+ (B.Index → K) where
  toFun u y := ∑ x, if indices A B e x = y then u x else 0
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp

private theorem pad_at (u : A.Index → K) (x : A.Index) : pad A B e u (indices A B e x) = u x := by
  classical
  simp [pad]

private theorem pad_off (u : A.Index → K) (x : B.Index)
    (hx : ∀ y, indices A B e y ≠ x) : pad A B e u x = 0 := by
  classical
  simp [pad, hx]

private theorem pad_restr (u : A.Index → K) :
    Raw.Restr {B with val := pad A B e u} {A with val := u} := by
  classical
  refine ⟨fun i x y => if e i y = x then 1 else 0, fun x => ?_⟩
  change (∑ y, if indices A B e y = x then u y else 0) =
    ∑ y, (∏ i, if e i (y i) = x i then (1:K) else 0) * u y
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.prod_boole, ← funext_iff, ite_mul, one_mul, zero_mul]
  rfl

variable [Nonempty ι] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
  (F : LocalNorm ι K) (hF : Extracts F) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
  (g : Character (r (cost f F q)))
include hf hF hq hq'

private theorem take_le (h : ∀ x, A.val x = B.val (indices A B e x)) :
    r (cost f F q) A ≤ r (cost f F q) B := by
  let L : (B.Index → K) →+ (A.Index → K) :=
    { toFun := fun u => u ∘ indices A B e
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hl := r_restr_le f hf F hq hq' B A L (funext h) zero_le_one
    (fun u => Raw.restr_of_val (fun i x => e i x) (fun _ => rfl))
    (fun u => (hF.le {A with val := L u} {B with val := u} e (fun _ => rfl)).trans_eq (one_mul _).symm)
  simpa only [Real.one_rpow, one_mul] using hl

private theorem pad_le (h : ∀ x, A.val x = B.val (indices A B e x)) (hs : Supported A B e) :
    r (cost f F q) B ≤ r (cost f F q) A := by
  have hv : B.val = pad A B e A.val := by
    funext x
    by_cases hx : ∃ y, indices A B e y = x
    · obtain ⟨y,rfl⟩ := hx
      rw [pad_at, h]
    rw [pad_off A B e _ _ (not_exists.mp hx)]
    by_contra hn
    exact hx (hs _ hn)
  have hn (u : A.Index → K) :
      F.norm {B with val := pad A B e u} ≤ 1 * F.norm {A with val := u} := by
    rw [one_mul]
    apply hF.ge {A with val := u} {B with val := pad A B e u} e (fun x => (pad_at A B e u x).symm)
    intro x hx
    by_contra! hz
    exact hx (pad_off A B e u x hz)
  have hl := r_restr_le f hf F hq hq' A B (pad A B e) hv zero_le_one (pad_restr A B e) hn
  simpa only [Real.one_rpow, one_mul] using hl

omit hf hF hq hq' [Nonempty ι] [Fintype ι] [DecidableEq ι] in
private def lift (X : Raw ι K) (i : ι) : (X.times A).site i ↪ (X.times B).site i :=
  (Function.Embedding.refl _).prodMap (e i)

theorem character_take (h : ∀ x, A.val x = B.val (indices A B e x)) :
    g.eval A ≤ g.eval B := by
  refine (g.inherits (valid_weighted f hf F hq hq') zero_le_one ?_).trans_eq (one_mul _)
  intro X
  rw [one_mul]
  apply take_le _ _ (lift A B e X) f hf F hF hq hq'
  exact fun x => congrArg (_ * ·) (h (fun i => (x i).2))

theorem character_pad (h : ∀ x, A.val x = B.val (indices A B e x)) (hs : Supported A B e) :
    g.eval A = g.eval B := by
  refine le_antisymm (character_take A B e f hf F hF hq hq' g h)
    ((g.inherits (valid_weighted f hf F hq hq') zero_le_one ?_).trans_eq (one_mul _))
  intro X
  rw [one_mul]
  refine pad_le _ _ (lift A B e X) f hf F hF hq hq'
    (fun x => congrArg (_ * ·) (h (fun i => (x i).2))) ?_
  intro x hx
  obtain ⟨y,hy⟩ := hs _ (right_ne_zero_of_mul hx)
  exact ⟨fun i => ((x i).1, y i), funext fun i => Prod.ext rfl (congrFun hy i)⟩

end
end ZilberPink.Spectrum.Local
