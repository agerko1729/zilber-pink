import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.Exponential
import ZilberPink.Spectrum.Lifting.Entries

/-!
# Truncating the expansion in chunk errors

Keep terms whose errors occupy at most a given fraction of the
positions. Re-expand each retained error into the original and
substituted values. The resulting coefficients are signs.
-/

namespace ZilberPink.Spectrum.Lift
noncomputable section
variable {n : ℕ} (P : Blocks n) (θ : ℝ)

abbrev Terms :=
  {t : Finset (Fin P.q) × Finset (Fin P.q) //
    t.2 ⊆ t.1 ∧ (∑ j ∈ t.1, (P.length j:ℝ)) ≤ θ*n}

namespace Terms

theorem card_le : Fintype.card (Terms P θ) ≤ 4 ^ P.q := by
  have h := Fintype.card_le_of_injective (fun t : Terms P θ => t.val) Subtype.val_injective
  simpa only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← mul_pow,show 2*2 = 4 from rfl] using h

variable {P θ} (t : Terms P θ)

def U := t.val.1
def V := t.val.2
def sign : ℤ := (-1)^(t.U.card - t.V.card)

@[simp] theorem norm_sign : ‖(t.sign:ℂ)‖ = 1 := by simp [sign]

theorem length_le : ∑ j ∈ t.V, (P.length j:ℝ) ≤ θ*n :=
  (Finset.sum_le_sum_of_subset_of_nonneg t.property.1 (fun _ _ _ => Nat.cast_nonneg _)).trans t.property.2

end Terms

private def small (U : Finset (Fin P.q)) : Prop := ∑ j ∈ U, (P.length j:ℝ) ≤ θ*n

open Classical in
private theorem sum_terms (f : Finset (Fin P.q) → Finset (Fin P.q) → ℂ) :
    ∑ t : Terms P θ, f t.U t.V = ∑ U ∈ Finset.univ.filter (small P θ), ∑ V ∈ U.powerset, f U V := by
  let s := Finset.univ.filter (fun t : Finset (Fin P.q) × Finset (Fin P.q) => t.2 ⊆ t.1 ∧ small P θ t.1)
  have he : ∑ t ∈ s, f t.1 t.2 = ∑ t : Terms P θ, f t.U t.V :=
    Finset.sum_subtype s (fun t => by simp [s,small]) (fun t => f t.1 t.2)
  rw [← he]
  simp only [s,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases h : small P θ U
  · simp only [h,and_true,if_true,← Finset.sum_filter]
    congr 1
    ext
    simp
  simp [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b a : ι → ℂ)

private def piece (U : Finset ι) := (∏ j ∈ U, (b j - a j)) * ∏ j ∈ Uᶜ, a j

private theorem prod_eq_pieces : ∏ j, b j = ∑ U, piece b a U := by
  simpa only [piece,sub_add_cancel] using Fintype.prod_add (fun j => b j - a j) a

private theorem expand_piece (U : Finset ι) :
    piece b a U = ∑ V ∈ U.powerset, (-1:ℂ)^(U.card-V.card) * ∏ j, (if j ∈ V then b j else a j) := by
  simp only [piece,sub_eq_add_neg,Finset.prod_add,Finset.sum_mul]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hs := Finset.mem_powerset.mp hV
  have hc : Uᶜ ⊆ Vᶜ := by
    intro j hj
    exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hj (hs h)
  have he : Vᶜ \ Uᶜ = U \ V := by ext; simp [and_comm]
  have hu := Finset.prod_sdiff (f := a) hc
  rw [he] at hu
  rw [Finset.prod_neg,Finset.card_sdiff_of_subset hs,Finset.prod_ite,
    Finset.filter_mem_eq_of_subset (Finset.subset_univ V),← Finset.sdiff_eq_filter,← Finset.compl_eq_univ_sdiff,
    ← hu]
  ring

open Classical in
private theorem remainder (b a : Fin P.q → ℂ) :
    (∏ j, b j) - (∑ t : Terms P θ, (t.sign:ℂ) * ∏ j, (if j ∈ t.V then b j else a j)) =
      ∑ U ∈ Finset.univ.filter (fun U => ¬ small P θ U), piece b a U := by
  let f (U V : Finset (Fin P.q)) := (-1:ℂ)^(U.card-V.card) * ∏ j, (if j ∈ V then b j else a j)
  simp only [Terms.sign,Int.cast_pow,Int.cast_neg,Int.cast_one]
  change _ - (∑ t : Terms P θ, f t.U t.V) = _
  rw [sum_terms,prod_eq_pieces b a,sub_eq_iff_eq_add']
  simp only [f,← expand_piece,Finset.sum_filter_add_sum_filter_not]

omit [Fintype ι] [DecidableEq ι] in
private theorem product_le (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ) (C : ℝ)
    (h : ∀ j, ‖z j‖ ≤ Real.exp (C*w j)) :
    ‖∏ j ∈ s, z j‖ ≤ Real.exp (C * ∑ j ∈ s, w j) := by
  rw [norm_prod,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h j)

private theorem piece_le (w : ι → ℝ) {C H : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ Real.exp (C*w j)) (he : ∀ j, ‖b j-a j‖ ≤ Real.exp ((C-H)*w j))
    (U : Finset ι) :
    ‖piece b a U‖ ≤ Real.exp (C * (∑ j, w j) - H * ∑ j ∈ U, w j) := by
  rw [piece,norm_mul]
  refine (mul_le_mul (product_le U _ _ _ he) (product_le Uᶜ _ _ _ ha)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Finset.sum_add_sum_compl U w]
  congr 1
  ring

private theorem bound (s : Finset (Finset ι)) (D : ℝ) (h : ∀ U ∈ s, ‖piece b a U‖ ≤ Real.exp D) :
    ‖∑ U ∈ s, piece b a U‖ ≤ Real.exp (Fintype.card ι + D) := by
  have hc : (s.card:ℝ) ≤ 2 ^ Fintype.card ι := by
    exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_finset)
  have hu : (2:ℝ) ^ Fintype.card ι ≤ Real.exp (Fintype.card ι) := by
    rw [← mul_one (Fintype.card ι:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith only [Real.add_one_le_exp 1]) _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (hc.trans hu) (Real.exp_pos _).le

/-- The discarded products have errors on more than θn positions. -/
theorem truncated_error (b a : Fin P.q → ℂ) {C H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ j, ‖a j‖ ≤ Real.exp (C * P.length j))
    (he : ∀ j, ‖b j-a j‖ ≤ Real.exp ((C-H) * P.length j)) :
    ‖(∏ j, b j) - ∑ t : Terms P θ, (t.sign:ℂ) * ∏ j, (if j ∈ t.V then b j else a j)‖ ≤
      Real.exp ((1+C-H*θ)*n) := by
  classical
  rw [remainder]
  have ht : ∑ j, (P.length j:ℝ) = n := by
    have hh : ∑ j, P.length j = n := by simpa using Fintype.card_congr P.pos
    exact_mod_cast hh
  refine (bound b a _ ((C-H*θ)*n) (fun U hU => ?_)).trans ?_
  · have hu : θ*n ≤ ∑ j ∈ U, (P.length j:ℝ) := le_of_not_ge (Finset.mem_filter.mp hU).2
    refine (piece_le b a (fun j => P.length j) ha he U).trans ?_
    rw [Real.exp_le_exp,ht]
    linarith only [mul_le_mul_of_nonneg_left hu hH]
  rw [Fintype.card_fin,Real.exp_le_exp]
  have hh : (P.q:ℝ) ≤ n := Nat.cast_le.mpr P.count_le
  linarith only [hh]

/-- Uniform error for a chunk obtained by multiplying the entries at its sites. -/
theorem chunk_error {c H : ℝ} {l : ℕ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hl : 0 < l)
    (hb : ∀ i, ‖b i‖ ≤ Real.exp (c*l)) (he : ∀ i, ‖b i-a i‖ ≤ Real.exp (-H*l)) :
    ‖∏ i,a i‖ ≤ Real.exp ((2+c)*(Fintype.card ι:ℝ)*l) ∧
    ‖(∏ i,b i)-(∏ i,a i)‖ ≤ Real.exp (((2+c)*(Fintype.card ι:ℝ)-H)*l) := by
  have hl' : (1:ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have ha (j) : ‖a j‖ ≤ Real.exp ((1+c)*l) := by
    have hu : Real.exp (-H*l) ≤ Real.exp (c*l) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr hH).trans hc) (Nat.cast_nonneg _))
    have ht : (2:ℝ) ≤ Real.exp l := by linarith only [Real.add_one_le_exp (l:ℝ),hl']
    calc
      _ ≤ ‖a j-b j‖ + ‖b j‖ := norm_le_norm_sub_add _ _
      _ ≤ Real.exp (c*l) + Real.exp (c*l) := by
        rw [norm_sub_rev]
        exact add_le_add ((he _).trans hu) (hb _)
      _ ≤ _ := by
        rw [← two_mul,add_mul,one_mul,Real.exp_add]
        exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
  have hd (j) : ‖b j-a j‖ ≤ Real.exp ((1+c-H)*l) :=
    (he _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Nat.cast_nonneg _)))
  have hcard : (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)*l :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hl'
  constructor
  · refine (product_le Finset.univ a (fun _ => l) _ ha).trans ?_
    rw [Real.exp_le_exp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith only [hcard,show (0:ℝ) ≤ Fintype.card ι from Nat.cast_nonneg _]
  have hzero : piece b a ∅ = ∏ i,a i := by simp [piece]
  rw [prod_eq_pieces b a,← Finset.sum_erase_add _ _ (Finset.mem_univ (∅:Finset ι)),hzero,add_sub_cancel_right]
  refine (bound b a _ (((1+c)*(Fintype.card ι:ℝ)-H)*l) (fun U hU => ?_)).trans ?_
  · have hu : (1:ℝ) ≤ U.card :=
      Nat.one_le_cast.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1).card_pos
    refine (piece_le b a (fun _ => l) ha hd U).trans ?_
    simp only [Real.exp_le_exp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) l) hu) hH
    linarith only [h]
  rw [Real.exp_le_exp]
  linarith only [hcard]

end
end ZilberPink.Spectrum.Lift

/-!
## The signed action of the lifted block maps

At the distinguished embeddings we estimate the error of the truncated
product before summing over the input. At the other embeddings we bound
the sum by the number of terms times the bound on each hybrid action.
-/

namespace ZilberPink.Spectrum.Lift
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {n : ℕ} (D R : Raw ι K) (P : Blocks n) (θ : ℝ)

def expansion {A : Type*} [CommRing A] (orig lifted : Entry D R P → A)
    (v : (R.power n).Index → A) (x : (D.power n).Index) : A :=
  ∑ t : Terms P θ, (t.sign:A) * action D R P (hybrid D R P orig lifted t.V) v x

theorem expansion_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (orig lifted : Entry D R P → A) (v : (R.power n).Index → A) (x) :
    f (expansion D R P θ orig lifted v x) =
      expansion D R P θ (f ∘ orig) (f ∘ lifted) (f ∘ v) x := by
  have h (U) : f ∘ hybrid D R P orig lifted U = hybrid D R P (f ∘ orig) (f ∘ lifted) U := by
    funext i
    exact apply_ite f _ _ _
  simp only [expansion,map_sum,map_mul,map_intCast,act_map,h]

private theorem sum_bound {J : Type*} [Fintype J] {f : J → ℂ} {a b : ℝ}
    (h : (Fintype.card J:ℝ) ≤ Real.exp a) (hf : ∀ i, ‖f i‖ ≤ Real.exp b) :
    ‖∑ i, f i‖ ≤ Real.exp (a+b) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

private theorem mul_bound {x y : ℂ} {a b : ℝ}
    (hx : ‖x‖ ≤ Real.exp a) (hy : ‖y‖ ≤ Real.exp b) :
    ‖x*y‖ ≤ Real.exp (a+b) := by
  rw [norm_mul,Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

private theorem add_bound {x y : ℂ} {a : ℝ}
    (hx : ‖x‖ ≤ Real.exp a) (hy : ‖y‖ ≤ Real.exp a) :
    ‖x+y‖ ≤ Real.exp (1+a) := by
  refine (norm_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [←two_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le

variable (orig lifted : Entry D R P → ℂ) (v : (R.power n).Index → ℂ) (x : (D.power n).Index)

theorem expansion_bound {α : ℂ} {δ H : ℝ} (hα : ‖α‖ ≤ Real.exp (δ*n))
    (h : ∀ U, (used P U:ℝ) ≤ θ*n → ‖action D R P (hybrid D R P orig lifted U) v x‖ ≤ Real.exp (-H*n)) :
    ‖α * expansion D R P θ orig lifted v x‖ ≤ Real.exp ((2+δ-H)*n) := by
  have hcard : (Fintype.card (Terms P θ):ℝ) ≤ Real.exp (2*n) := calc
    _ ≤ (4:ℝ)^n := by
      exact_mod_cast (Terms.card_le P θ).trans (Nat.pow_le_pow_right (by decide) P.count_le)
    _ ≤ _ := by
      rw [mul_comm,Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      rw [show (2:ℝ) = 1+1 from by norm_num, Real.exp_add]
      nlinarith only [Real.add_one_le_exp 1]
  have he : ‖expansion D R P θ orig lifted v x‖ ≤ Real.exp (2*n + -H*n) := by
    refine sum_bound hcard fun t => ?_
    rw [norm_mul, t.norm_sign,one_mul]
    exact h _ (by simpa only [used,Nat.cast_sum] using t.length_le)
  refine (mul_bound hα he).trans_eq ?_
  congr 1
  ring

private def coeff (u : Entry D R P → ℂ) (x : (D.power n).Index) (y : (R.power n).Index) :=
  ∏ j, u (address D R P x y j)

private theorem expand_coeff :
    expansion D R P θ orig lifted v x = ∑ y, v y *
      ∑ t : Terms P θ, (t.sign:ℂ) * coeff D R P (hybrid D R P orig lifted t.V) x y := by
  simp only [expansion,action,coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private theorem coeff_error (y : (R.power n).Index) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (ho : ∀ i, ‖orig i‖ ≤ Real.exp (c * P.length i.1.1))
    (he : ∀ i, ‖orig i - lifted i‖ ≤ Real.exp (-B * P.length i.1.1)) :
    ‖coeff D R P orig x y‖ ≤ Real.exp ((2+c)*Fintype.card ι*n) ∧
    ‖coeff D R P orig x y - ∑ t : Terms P θ,
      (t.sign:ℂ) * coeff D R P (hybrid D R P orig lifted t.V) x y‖ ≤
      Real.exp ((1+(2+c)*Fintype.card ι-B*θ)*n) := by
  let b j i := orig (address D R P x y (j,i))
  let a j i := lifted (address D R P x y (j,i))
  have hb j i : ‖b j i‖ ≤ Real.exp (c * P.length j) := ho _
  have ha j i : ‖b j i - a j i‖ ≤ Real.exp (-B * P.length j) := he _
  have hu (U) : coeff D R P (hybrid D R P orig lifted U) x y =
      ∏ j, (if j ∈ U then ∏ i, b j i else ∏ i, a j i) := by
    rw [coeff,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    change (∏ i, if j ∈ U then b j i else a j i) = _
    split <;> rfl
  have hx : coeff D R P orig x y = ∏ j, ∏ i, b j i := Fintype.prod_prod_type _
  rw [hx]
  constructor
  · have hl : ∑ j, (P.length j:ℝ) = n := by simpa [used] using congrArg (Nat.cast : ℕ → ℝ) (used_total P)
    rw [norm_prod,← hl,Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    exact (chunk_error (b j) (b j) hc hB (P.nonempty j) (hb j) (by simp [Real.exp_nonneg])).1
  simp_rw [hu]
  have hh j := chunk_error (b j) (a j) hc hB (P.nonempty j) (hb j) (ha j)
  exact truncated_error P θ _ _ hB (fun j => (hh j).1) (fun j => (hh j).2)

/-- Error in the action at a distinguished embedding, including the scalar coefficient. -/
theorem expansion_error {α α' : ℂ} {c B : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B) (ht : θ ≤ 1)
    (ho : ∀ i, ‖orig i‖ ≤ Real.exp (c * P.length i.1.1))
    (he : ∀ i, ‖orig i - lifted i‖ ≤ Real.exp (-B * P.length i.1.1))
    (hα : ‖α‖ ≤ Real.exp (c*n)) (heα : ‖α-α'‖ ≤ Real.exp (-B*n))
    (hv : ∀ y, ‖v y‖ ≤ Real.exp (c*n)) (hr : (Fintype.card R.Index:ℝ) ≤ Real.exp c) :
    ‖α * action D R P orig v x - α' * expansion D R P θ orig lifted v x‖ ≤
      Real.exp ((5+3*c+(2+c)*Fintype.card ι-B*θ)*n) := by
  let C := (2+c)*(Fintype.card ι:ℝ)
  have hcard : (Fintype.card (R.power n).Index : ℝ) ≤ Real.exp (c*n) := by
    rw [Raw.card_power_index,Nat.cast_pow,mul_comm c,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hr _
  have hw y := coeff_error D R P θ orig lifted x y hc hB ho he
  have hsize : ‖action D R P orig v x‖ ≤ Real.exp ((2*c+C)*n) := by
    refine (sum_bound hcard (fun y => mul_bound (hv y) (hw y).1)).trans_eq ?_
    congr 1
    dsimp only [C]
    ring
  have herr : ‖action D R P orig v x - expansion D R P θ orig lifted v x‖ ≤
      Real.exp ((1+2*c+C-B*θ)*n) := by
    rw [expand_coeff,action,← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine (sum_bound hcard (fun y => mul_bound (hv y) (hw y).2)).trans_eq ?_
    congr 1
    dsimp only [C]
    ring
  have hα' : ‖α'‖ ≤ Real.exp (1+c*n) := by
    rw [←sub_add_cancel α' α]
    refine add_bound ?_ hα
    rw [norm_sub_rev]
    exact heα.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr hB).trans hc) (Nat.cast_nonneg _)))
  let u := action D R P orig v x
  let w := expansion D R P θ orig lifted v x
  have hsmall : ‖(α-α')*u‖ ≤ Real.exp (1+c*n + (1+2*c+C-B*θ)*n) := by
    refine (mul_bound heα hsize).trans (Real.exp_le_exp.mpr ?_)
    have hd := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB ht) (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [hd,mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]
  change ‖α*u - α'*w‖ ≤ Real.exp ((5+3*c+C-B*θ)*n)
  rw [show α*u - α'*w = (α-α')*u + α'*(u-w) by ring]
  refine (add_bound hsmall (mul_bound hα' herr)).trans (Real.exp_le_exp.mpr ?_)
  have : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  linarith only [this]

end
end ZilberPink.Spectrum.Lift
