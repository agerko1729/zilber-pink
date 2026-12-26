import ZilberPink.Spectrum.Square.Scaffold
import ZilberPink.Spectrum.Local.MatrixPrices

/-!
# From shared bits to arbitrary alphabets

In §A8 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, a power of a label fits between adjacent powers
of a binary label. Monotonicity under coordinate extraction
and multiplicativity make the exponent independent of the
alphabet. The support of the label can be any nonempty subset.
-/

namespace ZilberPink.Spectrum.Local
noncomputable section
variable {ι κ : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem diag_val (i : κ) {d : ℕ} (x : κ → Fin d) :
    (Raw.diagonal d : Raw κ K).val x = if ∀ j, x j = x i then 1 else 0 := by
  classical
  have h (a : Fin d) : (fun _ => a) = x ↔ a = x i ∧ ∀ j, x j = x i := by
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl,hx⟩; exact funext fun j => (hx j).symm
  by_cases hx : ∀ j, x j = x i <;> simp [Raw.diagonal,h,hx]

omit [DecidableEq κ] in
private theorem diag_pow [Nonempty κ] (d n : ℕ) :
    ((Raw.diagonal d : Raw κ K).power n).Relabel (.diagonal (d^n)) := by
  let e : (Fin n → Fin d) ≃ Fin (d^n) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun _ => e,fun x => ?_⟩
  let i := Classical.arbitrary κ
  change (∏ j, (Raw.diagonal d : Raw κ K).val (fun k => x k j)) =
    (Raw.diagonal (d^n) : Raw κ K).val (fun k => e (x k))
  simp only [diag_val i, Fintype.prod_boole]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ fun j => congrArg e (funext fun k => h₁ k j)).elim
  · exact (h₁ fun k j => congrFun (e.injective (h₂ j)) k).elim
  · rfl

theorem label_univ [Nonempty ι] (d : ℕ) :
    (Scaffold.label K d (Finset.univ : Finset ι)).Relabel (.diagonal d) := by
  let S := (Finset.univ : Finset ι)
  let p (i : ι) : S := ⟨i,Finset.mem_univ i⟩
  let e (i : ι) : (Scaffold.label K d S).site i ≃ Fin d :=
    { toFun := fun x => x ⟨p i,rfl⟩
      invFun := fun t _ => t
      left_inv := fun x => funext fun j => congrArg x (Subtype.ext (Subtype.ext j.2.symm))
      right_inv := fun _ => rfl }
  refine ⟨e, fun x => ?_⟩
  let i := Classical.arbitrary ι
  change (Raw.diagonal d : Raw ↥S K).val (fun j => e j.val (x j.val)) =
    (Raw.diagonal d : Raw ι K).val (fun j => e j (x j))
  rw [diag_val (p i), diag_val i]
  exact if_congr ⟨fun h j => h (p j),fun h j => h j.val⟩ rfl rfl

private def mergeEmbedding (g : κ → ι) {A B : Raw κ K} (e : ∀ j, A.site j ↪ B.site j) (i : ι) :
    (Raw.merge g A).site i ↪ (Raw.merge g B).site i :=
  ⟨fun x j => e j.val (x j),fun _ _ h => funext fun j => (e j.val).injective (congrFun h j)⟩

variable [Nonempty ι] [NumberField K] [Scaling K]
    (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (v : Places K)
    (ψ : Character (r (cost f (Scaled.placesNorm v) q)))
include hf hq hq'

private theorem take_merged (g : κ → ι) (A B : Raw κ K) (e : ∀ j, A.site j ↪ B.site j)
    (he : ∀ x, A.val x = B.val (fun j => e j (x j))) :
    ψ.eval (Raw.merge g A) ≤ ψ.eval (Raw.merge g B) :=
  character_take _ _ (mergeEmbedding g e) f hf _ (extracts_places v) hq hq' ψ
    (fun x => he (Raw.mergeIndex g A x))

private theorem pad_merged (g : κ → ι) (A B : Raw κ K) (e : ∀ j, A.site j ↪ B.site j)
    (he : ∀ x, A.val x = B.val (fun j => e j (x j)))
    (hs : ∀ x, B.val x ≠ 0 → ∃ y : A.Index, (fun j => e j (y j)) = x) :
    ψ.eval (Raw.merge g A) = ψ.eval (Raw.merge g B) := by
  refine character_pad _ _ (mergeEmbedding g e) f hf _ (extracts_places v) hq hq' ψ
    (fun x => he (Raw.mergeIndex g A x)) fun x hx => ?_
  obtain ⟨y,hy⟩ := hs (Raw.mergeIndex g B x) hx
  exact ⟨(Raw.mergeIndex g A).symm y,(Raw.mergeIndex g B).injective hy⟩

private theorem power_merged (g : κ → ι) (A : Raw κ K) (n : ℕ) :
    ψ.eval (Raw.merge g (A.power n)) = ψ.eval (Raw.merge g A)^n := by
  have h : (Raw.merge g (A.power n)).Relabel ((Raw.merge g A).power n) :=
    ⟨fun _ => ⟨fun x j k => x k j,fun x k j => x j k,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  have hr := valid_weighted f hf (Scaled.placesNorm v) hq hq'
  rw [ψ.relabel hr h, ψ.power hr]

open private dyadic_le from ZilberPink.Spectrum.Normalization in
theorem label_of_two (S : Finset ι) (hs : S.Nonempty) {u : ℝ} (hu : 0 ≤ u)
    (h₂ : ψ.eval (Scaffold.label K 2 S) = (2:ℝ)^u) (d : ℕ) (hd : 0 < d) :
    ψ.eval (Scaffold.label K d S) = (d:ℝ)^u := by
  letI : Nonempty ↥S := hs.coe_sort
  let p := fun n => ψ.eval (Scaffold.label K n S)
  let w := fun n : ℕ => (n:ℝ)^u
  let g : ↥S → ι := Subtype.val
  have hp : Monotone p := by
    intro a b hab
    let e := Fin.castLEEmb hab
    refine take_merged f hf hq hq' v ψ g (.diagonal a) (.diagonal b) (fun _ => e) fun x => ?_
    simp only [diag_val (Classical.arbitrary ↥S)]
    exact if_congr ⟨fun h j => congrArg e (h j),fun h j => e.injective (h j)⟩ rfl rfl
  have hw : Monotone w := fun _ _ h => Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) hu
  have hp' (a j : ℕ) : p (a^j) = p a ^ j := by
    obtain ⟨e,he⟩ := diag_pow (κ:=↥S) (K:=K) a j
    have h := pad_merged f hf hq hq' v ψ g _ _ (fun i => (e i).toEmbedding) he
      (fun x _ => ⟨fun i => (e i).symm (x i),funext fun i => (e i).apply_symm_apply _⟩)
    exact h.symm.trans (power_merged f hf hq hq' v ψ g _ j)
  have hw' (a j : ℕ) : w (a^j) = w a ^ j := by
    simp only [w,Nat.cast_pow,Real.rpow_pow_comm (Nat.cast_nonneg a)]
  have heq : p 2 = w 2 := by simpa only [p,w,Nat.cast_ofNat] using h₂
  have hn n : 0 ≤ p n := (ψ.bounds (valid_weighted f hf (Scaled.placesNorm v) hq hq') _).1
  have hm n : 0 ≤ w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact le_antisymm (dyadic_le hp hw hp' hw' heq (hm 2) hd (hm d))
    (dyadic_le hw hp hw' hp' heq.symm (hn 2) hd (hn d))

theorem diagonal_of_two {u : ℝ} (hu : 0 ≤ u) (h₂ : ψ.eval (.diagonal 2) = (2:ℝ)^u)
    (d : ℕ) (hd : 0 < d) : ψ.eval (.diagonal d) = (d:ℝ)^u := by
  have h n := ψ.relabel (valid_weighted f hf (Scaled.placesNorm v) hq hq') (label_univ n)
  exact (h d).symm.trans (label_of_two f hf hq hq' v ψ Finset.univ Finset.univ_nonempty hu
    ((h 2).trans h₂) d hd)

end
end ZilberPink.Spectrum.Local

/-!
## Direct sum prices on a subset of legs

This is the two-summand rule in §A8 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*. The binomial grouping of
powers in Local.DirectSum applies to arrays on any nonempty
subset, evaluated after inserting unit legs on the complement.
At exponent zero the price of the sum is the larger price.
-/

namespace ZilberPink.Spectrum.Local
noncomputable section

open private groupTerm piece embedding sum_piece from ZilberPink.Spectrum.Local.DirectSum in
open private le_of_linear_factor sum_le_linear from ZilberPink.Spectrum.Normalization in
private theorem direct_max_price {ι : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (Ψ : Raw ι K → ℝ) (hn : ∀ T, 0 ≤ Ψ T)
    (hm : ∀ T U, Ψ (T.times U) = Ψ T * Ψ U)
    (hpow : ∀ T n, Ψ (T.power n) = (Ψ T)^n)
    (hs : ∀ (T : Raw ι K) (a b : T.Index → K),
      Ψ {T with val := a+b} ≤ Ψ {T with val := a} + Ψ {T with val := b})
    (hp : ∀ T i b, Ψ (mask T i b) ≤ Ψ T)
    (hpad : ∀ (T U : Raw ι K) (e : ∀ i, T.site i ↪ U.site i),
      (∀ x, T.val x = U.val (fun i => e i (x i))) →
      (∀ x, U.val x ≠ 0 → ∃ y : T.Index, (fun i => e i (y i)) = x) → Ψ T = Ψ U)
    (hd : ∀ k : ℕ, 0 < k → Ψ (.diagonal k) = 1) (A B : Raw ι K) :
    Ψ (A.plus B) = max (Ψ A) (Ψ B) := by
  have hsum (T : Raw ι K) (a : ℕ → T.Index → K) (n : ℕ) :
      Ψ {T with val := ∑ j ∈ Finset.range (n+1), a j} ≤
        ∑ j ∈ Finset.range (n+1), Ψ {T with val := a j} := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ _ (n+1)]
      exact (hs T _ _).trans (add_le_add_left ih _)
  let i := Classical.arbitrary ι
  have he (n k : ℕ) (hk : k ≤ n) : Ψ (piece A B i n k) = Ψ A^k * Ψ B^(n-k) := by
    obtain ⟨e,h₁,h₂⟩ := embedding A B i n k
    rw [← hpad _ _ e h₁ h₂,groupTerm,hm,hm,hpow,hpow,hd _ (Nat.choose_pos hk),mul_one]
  let M := max (Ψ A) (Ψ B)
  have hM : 0 ≤ M := (hn A).trans (le_max_left _ _)
  apply le_antisymm
  · refine le_of_linear_factor (C := 1) hM fun n => ?_
    have hl := hsum ((A.plus B).power n) (fun k x => (piece A B i n k).val x) n
    rw [← sum_piece,hpow] at hl
    refine hl.trans (sum_le_linear fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    change Ψ (piece A B i n k) ≤ M^n
    rw [he n k hk']
    calc
      _ ≤ M^k * M^(n-k) := mul_le_mul
        (pow_le_pow_left₀ (hn A) (le_max_left _ _) _) (pow_le_pow_left₀ (hn B) (le_max_right _ _) _)
        (pow_nonneg (hn B) _) (pow_nonneg hM _)
      _ = M^n := by rw [← pow_add,Nat.add_sub_of_le hk']
  have hb (k : ℕ) (hk : k ≤ 1) : Ψ A^k * Ψ B^(1-k) ≤ Ψ (A.plus B) := by
    rw [← he 1 k hk,← pow_one (Ψ (A.plus B)),← hpow]
    exact hp _ _ _
  exact max_le (by simpa using hb 1 le_rfl) (by simpa using hb 0 (Nat.zero_le 1))

variable {ι κ : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [NumberField K] [Scaling K]
    (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (v : Places K)
    (ψ : Character (r (cost f (Scaled.placesNorm v) q)))
include hf hq hq'

private theorem times_merged (g : κ → ι) (A B : Raw κ K) :
    ψ.eval (Raw.merge g (A.times B)) = ψ.eval (Raw.merge g A) * ψ.eval (Raw.merge g B) := by
  have h : (Raw.merge g (A.times B)).Relabel ((Raw.merge g A).times (Raw.merge g B)) :=
    ⟨fun j => Equiv.arrowProdEquivProdArrow {i // g i = j}
      (fun i => A.site i.val) (fun i => B.site i.val),fun _ => rfl⟩
  rw [ψ.relabel (valid_weighted f hf _ hq hq') h, ψ.times]

private theorem add_merged (g : κ → ι) (A : Raw κ K) (a b : A.Index → K) :
    ψ.eval (Raw.merge g {A with val := a+b}) ≤
      ψ.eval (Raw.merge g {A with val := a}) + ψ.eval (Raw.merge g {A with val := b}) :=
  ψ.add (valid_weighted f hf _ hq hq') (Raw.merge g A) (a ∘ Raw.mergeIndex g A) (b ∘ Raw.mergeIndex g A)

private theorem mask_merged (g : κ → ι) (A : Raw κ K) (i : κ) (b : A.site i → Bool) :
    ψ.eval (Raw.merge g (mask A i b)) ≤ ψ.eval (Raw.merge g A) :=
  (weightedPrice f hf _ hq hq' ψ (mask_places v)).project (Raw.merge g A) (g i) (fun x => b (x ⟨i,rfl⟩))

theorem direct_on (S : Finset ι) (hs : S.Nonempty) {u : ℝ} (hu : 0 < u)
    (h₂ : ψ.eval (Scaffold.label K 2 S) = (2:ℝ)^u) (A B : Raw ↥S K) :
    let Ψ := fun T : Raw ↥S K => ψ.eval (Raw.merge Subtype.val T)
    Ψ (A.plus B)^u⁻¹ = Ψ A^u⁻¹ + Ψ B^u⁻¹ := by
  letI : Nonempty ↥S := hs.coe_sort
  intro Ψ
  let g : ↥S → ι := Subtype.val
  exact direct_price Ψ (fun _ => (ψ.bounds (valid_weighted f hf _ hq hq') _).1)
    (times_merged f hf hq hq' v ψ g) (add_merged f hf hq hq' v ψ g)
    (mask_merged f hf hq hq' v ψ g) (pad_merged f hf hq hq' v ψ g)
    hu (label_of_two f hf hq hq' v ψ S hs hu.le h₂) A B

theorem direct_max_on (S : Finset ι) (hs : S.Nonempty)
    (h₂ : ψ.eval (Scaffold.label K 2 S) = 1) (A B : Raw ↥S K) :
    let Ψ := fun T : Raw ↥S K => ψ.eval (Raw.merge Subtype.val T)
    Ψ (A.plus B) = max (Ψ A) (Ψ B) := by
  letI : Nonempty ↥S := hs.coe_sort
  intro Ψ
  let g : ↥S → ι := Subtype.val
  have hd := label_of_two f hf hq hq' v ψ S hs (u := 0) le_rfl (by simpa using h₂)
  simp only [Real.rpow_zero] at hd
  exact direct_max_price Ψ (fun _ => (ψ.bounds (valid_weighted f hf _ hq hq') _).1)
    (times_merged f hf hq hq' v ψ g) (power_merged f hf hq hq' v ψ g) (add_merged f hf hq hq' v ψ g)
    (mask_merged f hf hq hq' v ψ g) (pad_merged f hf hq hq' v ψ g) hd A B

theorem direct_of_two {u : ℝ} (hu : 0 < u) (h₂ : ψ.eval (.diagonal 2) = (2:ℝ)^u)
    (A B : Raw ι K) : ψ.eval (A.plus B)^u⁻¹ = ψ.eval A^u⁻¹ + ψ.eval B^u⁻¹ :=
  direct_of_labels f hf hq hq' v ψ hu (diagonal_of_two f hf hq hq' v ψ hu.le h₂) A B

theorem direct_max_of_two (h₂ : ψ.eval (.diagonal 2) = 1) (A B : Raw ι K) :
    ψ.eval (A.plus B) = max (ψ.eval A) (ψ.eval B) := by
  let P := weightedPrice f hf _ hq hq' ψ (mask_places v)
  have hd := diagonal_of_two f hf hq hq' v ψ (u := 0) le_rfl (by simpa using h₂)
  simp only [Real.rpow_zero] at hd
  exact direct_max_price ψ.eval P.nonneg P.times (ψ.power (valid_weighted f hf _ hq hq')) P.add
    P.project (fun T U e => character_pad T U e f hf _ (extracts_places v) hq hq' ψ) hd A B

end
end ZilberPink.Spectrum.Local
