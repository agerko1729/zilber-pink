import ZilberPink.Spectrum.Adelic.Operations

/-!
# Operator bounds for local prices

A matrix acts on a vector of entries over the number field.
Bound its Euclidean operator norm at an infinite place and
its maximum-norm operator norm at a finite place. The bound
persists with arbitrary spectator indices.
-/

namespace ZilberPink.Spectrum.Adelic.Operator
noncomputable section
variable {I O : Type} [Fintype I] {K : Type*} [Field K]

def act (M : O → I → K) : (I → K) →+ (O → K) where
  toFun u y := ∑ x, M y x * u x
  map_zero' := by ext; simp
  map_add' u v := by ext; simp [mul_add,Finset.sum_add_distrib]

variable [NumberField K] [Scaling K] [Fintype O]

/-- Bounds tested on vectors with entries in the ground field.
Use squared Euclidean norms and upper bounds on the maximum,
so the empty alphabet needs no convention. -/
def Bound (v : Places K) (M : O → I → K) (b : ℝ) : Prop :=
  match v with
  | .inl w => ∀ u : I → K, ∑ y, ‖w.embedding (act M u y)‖^2 ≤ b^2 * ∑ x, ‖w.embedding (u x)‖^2
  | .inr w => ∀ (u : I → K) (r : ℝ), 0 ≤ r → (∀ x, Scaled.finiteAbs w (u x) ≤ r) →
      ∀ y, Scaled.finiteAbs w (act M u y) ≤ b*r

variable {v : Places K} {M : O → I → K} {b : ℝ}

/-- A permutation of basis indices is a contraction at every place. -/
theorem bound_equiv (e : O ≃ I) (h : ∀ u y, act M u y = u (e y)) : Bound v M 1 := by
  cases v with
  | inl w =>
    intro u
    simp only [h,one_pow,one_mul]
    exact (e.sum_comp (fun x => ‖w.embedding (u x)‖^2)).le
  | inr w => exact fun u r _ hu y => by rw [h,one_mul]; exact hu _

/-- Operator bounds multiply on a product of alphabets. -/
theorem Bound.product {I₁ I₂ O₁ O₂ : Type} [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂]
    {A : O₁ → I₁ → K} {B : O₂ → I₂ → K} {a : ℝ}
    (hA : Bound v A a) (hB : Bound v B b) (hb : 0 ≤ b) (e : I₁ × I₂ ≃ I) (f : O₁ × O₂ ≃ O)
    (he : ∀ y z i j, M (f (y,z)) (e (i,j)) = A y i * B z j) :
    Bound v M (a*b) := by
  let H (u : I → K) (z : O₂) (i : I₁) := act B (fun j => u (e (i,j))) z
  have hu (u : I → K) (y : O₁) (z : O₂) : act M u (f (y,z)) = act A (H u z) y := by
    change ∑ x, M _ x * u x = ∑ i, A y i * ∑ j, B z j * u (e (i,j))
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp only [he,Finset.mul_sum,mul_assoc]
  cases v with
  | inl w =>
    intro u
    rw [← f.sum_comp,← e.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [hu]
    calc
      _ ≤ ∑ z, a^2 * ∑ i, ‖w.embedding (H u z i)‖^2 := Finset.sum_le_sum fun z _ => hA _
      _ = a^2 * ∑ i, ∑ z, ‖w.embedding (H u z i)‖^2 := by rw [← Finset.mul_sum,Finset.sum_comm]
      _ ≤ a^2 * ∑ i, b^2 * ∑ j, ‖w.embedding (u (e (i,j)))‖^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hB _) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,mul_pow,mul_assoc]
  | inr w =>
    intro u r hr hx k
    obtain ⟨⟨y,z⟩,rfl⟩ := f.surjective k
    rw [hu,mul_assoc]
    exact hA _ _ (mul_nonneg hb hr) (fun i => hB _ r hr (fun j => hx (e (i,j))) z) y

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Bound.norm {X Y : Raw ι K} {L : Y.Index → X.Index → K}
    (hL : Bound v L b) (hb : 0 ≤ b) (u : X.Index → K) :
    (Scaled.placesNorm v).norm (Y.replace (act L u)) ≤ b * (Scaled.placesNorm v).norm (X.replace u) := by
  cases v with
  | inl w =>
    have hu := Real.sqrt_le_sqrt (hL u)
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb] at hu
    exact hu
  | inr w =>
    let N := LocalNorm.maximum (ι:=ι) (Scaled.finiteAbs w)
    refine LocalNorm.maximum_le _ _ (mul_nonneg hb (N.nonneg _)) ?_
    exact hL u _ (N.nonneg _) (fun x => N.entry_le (X.replace u) x)

/-- Entries of the tensor product of the site matrices. -/
def tensor {X Y : ι → Type} (M : ∀ i, Y i → X i → K)
    (y : ∀ i, Y i) (x : ∀ i, X i) := ∏ i, M i (y i) (x i)

theorem tensor_bound {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (M : ∀ i, Y i → X i → K) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, Bound v (M i) (b i)) : Bound v (tensor M) (∏ i, b i) := by
  classical
  rcases isEmpty_or_nonempty ι with h₀ | hj
  · haveI := h₀
    rw [Fintype.prod_empty]
    apply bound_equiv (Equiv.ofUnique _ _)
    intro u y
    change ∑ x, tensor M y x * u x = _
    rw [Fintype.sum_unique]
    simp only [tensor,Fintype.prod_empty,one_mul]
    exact congrArg u (Subsingleton.elim _ _)
  let j := Classical.choice hj
  let M' (i : {i : ι // i ≠ j}) := M i.val
  let b' (i : {i : ι // i ≠ j}) := b i.val
  have h' := tensor_bound M' b' (fun i => hb i.val) (fun i => h i.val)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  refine (h j).product h' (Finset.prod_nonneg fun i _ => hb i.val)
    (Equiv.piSplitAt j X).symm (Equiv.piSplitAt j Y).symm ?_
  intro y z k l
  rw [tensor, Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [Equiv.piSplitAt_symm_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp [M',i.property]
termination_by Fintype.card ι
decreasing_by exact Fintype.card_subtype_lt (x:=j) (not_not_intro rfl)

end
end ZilberPink.Spectrum.Adelic.Operator

/-!
## Restrictions by bounded site operators

Each site operator survives grouping into any chart. Its
extension by the identity on arbitrary spectator indices
is still a tensor restriction with the same norm bound.
This gives the local map inequality in §§A7–A9 of OpenAI's
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic
open Tensor
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}

namespace Operator
variable {C D : Config ℂ}

private def split (f : C.leg → D.leg) (A : Raw D.leg K) (X : Raw C.leg K) :
    A.Index × X.Index ≃ (A.times (Raw.merge f X)).Index :=
  (Equiv.prodCongr (Equiv.refl _) (Raw.mergeIndex f X).symm).trans
    (Equiv.arrowProdEquivProdArrow D.leg A.site (Raw.merge f X).site).symm

/-- It suffices to bound the operator on the ungrouped full
format. The bound automatically holds for every extra array. -/
theorem uniform (hw : ∀ D, 0 ≤ W D) (v : Places K) (X Y : Raw C.leg K)
    (M : ∀ i, Y.site i → X.site i → K)
    (hY : ∀ y, Y.val y = ∑ x, (∏ i, M i (y i) (x i)) * X.val x)
    {b : ℝ} (hb : 0 ≤ b) (hM : Bound v (tensor M) b) : Uniform F C C v X Y 0 b := by
  classical
  intro D f g hd hf hg A
  have he : g = f := funext fun i => hd (congrFun (hg.symm.trans hf) i)
  subst g
  let U := A.times (Raw.merge f X)
  let V := A.times (Raw.merge f Y)
  let N (j : D.leg) (y : V.site j) (x : U.site j) :=
    if x.1 = y.1 then ∏ i : {i // f i = j}, M i (y.2 i) (x.2 i) else 0
  let δ (u w : A.Index) := if w = u then (1:K) else 0
  have hδ : Bound v δ 1 := bound_equiv (Equiv.refl _) (fun u y => by simp [act,δ])
  have hprod (u : A.Index) (y : Y.Index) (w : A.Index) (x : X.Index) :
      tensor N (split f A Y (u,y)) (split f A X (w,x)) = δ u w * tensor M y x := by
    change (∏ j, if w j = u j then ∏ i : {i // f i = j}, M i (y i) (x i) else 0) = _
    rw [Fintype.prod_ite_zero,Fintype.prod_fiberwise f (fun i => M i (y i) (x i))]
    simp only [← funext_iff,δ,tensor,ite_mul,one_mul,zero_mul]
  have hbound : Bound v (tensor N) b := by
    simpa only [one_mul] using hδ.product hM hb (split f A X) (split f A Y) hprod
  refine ⟨act (tensor N), ?_, fun u => ⟨hbound.norm hb u, fun hne => ?_⟩⟩
  · funext z
    obtain ⟨⟨u,y⟩,rfl⟩ := (split f A Y).surjective z
    change A.val u * Y.val y = ∑ x, tensor N (split f A Y (u,y)) x * U.val x
    rw [← (split f A X).sum_comp, Fintype.sum_prod_type]
    simp only [hprod,δ,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [hY,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  let T := V.replace (act (tensor N) u)
  have hr : T.Restr (U.replace u) := ⟨N,fun _ => rfl⟩
  have hl := F.mono D _ _ (blocked_of_le (restricts.mpr hr))
  have hp : 0 < F.eval D (ofRaw T) := zero_lt_one.trans_le
    (by simpa using F.mono D _ _ (blocked_of_le (bounded.one hne)))
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp hl) (hw D)

end Operator

namespace Evaluation
variable (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D)
    (C : Config ℂ) (v : Places K) (X Y : Raw C.leg K)
    (M : ∀ i, Y.site i → X.site i → K)
    (hY : ∀ y, Y.val y = ∑ x, (∏ i, M i (y i) (x i)) * X.val x)
include ht hw hY

theorem operator_bound {b : ℝ} (hb : 0 ≤ b) (hM : Operator.Bound v (Operator.tensor M) b) :
    U.val.val C v Y ≤ U.val.val C v X * b^τ := by
  simpa only [Real.exp_zero,mul_one] using (Operator.uniform (F:=F) hw v X Y M hY hb hM).bound ht hb U

/-- The factors are the single-site operator bounds. -/
theorem operators (b : C.leg → ℝ) (hb : ∀ i, 0 ≤ b i) (hM : ∀ i, Operator.Bound v (M i) (b i)) :
    U.val.val C v Y ≤ U.val.val C v X * (∏ i, b i)^τ :=
  U.operator_bound ht hw C v X Y M hY (Finset.prod_nonneg fun i _ => hb i)
    (Operator.tensor_bound M b hb hM)

end Evaluation
end
end ZilberPink.Spectrum.Adelic

/-!
## A restriction on one site

Insert one input letter and carry all other letters back by
the given bijections. The bound only involves the matrix at
the selected site.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]

/-- Input string for a single-site transformation. -/
def Operator.splice {ι : Type} [DecidableEq ι] {X Y : Raw ι K} (j : ι)
    (e : ∀ i, i ≠ j → Y.site i ≃ X.site i) (y : Y.Index) (a : X.site j) : X.Index :=
  (Equiv.piSplitAt j X.site).symm (a,fun i => e i.val i.property (y i.val))

/-- A single-site norm bound gives a price factor `b^τ`,
even when other legs sit at the same position. -/
theorem Evaluation.single_operator {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : Places K)
    (X Y : Raw C.leg K) (j : C.leg) (L : Y.site j → X.site j → K)
    (e : ∀ i, i ≠ j → Y.site i ≃ X.site i)
    (hY : ∀ y, Y.val y = ∑ a, L (y j) a * X.val (Operator.splice j e y a))
    {b : ℝ} (hb : 0 ≤ b) (hL : Operator.Bound v L b) :
    U.val.val C v Y ≤ U.val.val C v X * b^τ := by
  classical
  let M (i : C.leg) : Y.site i → X.site i → K :=
    if hi : i = j then hi.symm ▸ L else fun y x => if x = e i hi y then 1 else 0
  let β (i : C.leg) := if i = j then b else 1
  have hβ (i : C.leg) : 0 ≤ β i := by unfold β; split_ifs <;> positivity
  have hM (i : C.leg) : Operator.Bound v (M i) (β i) := by
    by_cases h : i = j
    · subst i
      simpa [M,β] using hL
    simp only [M,β,if_neg h,dif_neg h]
    exact Operator.bound_equiv (e i h) (fun u y => by simp [Operator.act])
  let r := (Equiv.piSplitAt j X.site).symm
  let skip (y : Y.Index) (i : {i // i ≠ j}) := e i.val i.property (y i.val)
  have hm (y : Y.Index) (a : X.site j) (z : ∀ i : {i // i ≠ j}, X.site i.val) :
      ∏ i, M i (y i) (r (a,z) i) = if z = skip y then L (y j) a else 0 := by
    have he (i : {i // i ≠ j}) :
        M i.val (y i.val) (r (a,z) i.val) = if z i = skip y i then 1 else 0 := by
      simp [M,r,i.property,skip]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    simp_rw [he]
    rw [Fintype.prod_ite_zero]
    simp [M,r,← funext_iff]
  have hval (y : Y.Index) : Y.val y = ∑ x, (∏ i, M i (y i) (x i)) * X.val x := by
    rw [hY,← r.sum_comp,Fintype.sum_prod_type]
    simp only [hm,ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hprod : ∏ i, β i = b := by simp [β]
  simpa only [hprod] using U.operators ht hw C v X Y M hval β hβ hM

end
end ZilberPink.Spectrum.Adelic

/-!
## Extending local operator inequalities

Approximate the input and the site matrices simultaneously.
A continuous upper bound on the operator norm avoids any
requirement that the approximants stay contractions.
-/

namespace ZilberPink.Spectrum.Adelic.Operator
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Scaling K] [NormedField L]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : Places K) (j : K →+* L)

abbrev Table {ι : Type} (X Y : Raw ι L) (S : Type*) := ∀ i, Y.site i → X.site i → S

def mapTable {ι : Type} {X Y : Raw ι L} (M : Table X Y K) :
    Table X Y L := fun i y x => j (M i y x)

variable (X Y : Raw C.leg L)

theorem continuous_tensor : Continuous (fun M : Table X Y L => tensor M) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro x
  unfold tensor
  fun_prop

include ht hw in
theorem extend_bound (hj : DenseRange j) (P : Raw C.leg L → ℝ)
    (hcP : ∀ T : Raw C.leg L, Continuous (fun u => P (T.replace u)))
    (heP : ∀ T : Raw C.leg K, P (T.mapField j) = U.val.val C v T)
    (M : Table X Y L) (hY : ∀ y, Y.val y = ∑ x, (∏ i, M i (y i) (x i)) * X.val x)
    (B : Table X Y L → ℝ) (hc : Continuous B)
    (hB : ∀ A : Table X Y K, 0 ≤ B (mapTable j A) ∧ Bound v (tensor A) (B (mapTable j A))) :
    P Y ≤ P X * B M ^ τ := by
  let r (p : (X.Index → L) × Table X Y L) := act (tensor p.2) p.1
  have hr : Continuous r := by
    apply continuous_pi
    intro y
    change Continuous (fun p : (X.Index → L) × Table X Y L =>
      ∑ x, (∏ i, p.2 i (y i) (x i)) * p.1 x)
    fun_prop
  let Q (p : (X.Index → L) × Table X Y L) :=
    P (Y.replace (r p)) ≤ P (X.replace p.1) * B p.2 ^ τ
  have hp : IsClosed {p | Q p} := isClosed_le ((hcP Y).comp hr)
    (((hcP X).comp continuous_fst).mul
      ((Real.continuous_rpow_const ht.le).comp (hc.comp continuous_snd)))
  have hd : DenseRange (mapTable j (X:=X) (Y:=Y)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => DenseRange.piMap fun _ => hj
  have heX : DenseRange (fun u : X.Index → K => j ∘ u) := DenseRange.piMap fun _ => hj
  have hy : Y.replace (r (X.val,M)) = Y := by
    have he : r (X.val,M) = Y.val := funext fun y => (hY y).symm
    rw [he]
    rfl
  suffices Q (X.val,M) by
    change P (Y.replace (r (X.val,M))) ≤ _ at this
    rwa [hy] at this
  refine (heX.prodMap hd).induction_on (X.val,M) hp ?_
  rintro ⟨u,A⟩
  let X' : Raw C.leg K := ⟨X.site,u⟩
  let Y' : Raw C.leg K := ⟨Y.site,act (tensor A) u⟩
  have he : r (j ∘ u,mapTable j A) = (Y'.mapField j).val := by
    funext y
    change _ = j (∑ x, (∏ i, A i (y i) (x i)) * u x)
    simp only [map_sum,map_mul,map_prod]
    rfl
  change P (Y.replace (r (j ∘ u,mapTable j A))) ≤ P (X'.mapField j) * B (mapTable j A) ^ τ
  rw [he]
  change P (Y'.mapField j) ≤ _
  rw [heP,heP]
  exact Evaluation.operator_bound U ht hw C v X' Y' A (fun _ => rfl) (hB A).1 (hB A).2

end
end ZilberPink.Spectrum.Adelic.Operator
