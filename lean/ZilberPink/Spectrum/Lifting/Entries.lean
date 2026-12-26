import ZilberPink.Spectrum.Accuracy
import ZilberPink.Spectrum.Lifting.Moments
import ZilberPink.Spectrum.Lifting.Rounding

/-!
# Entry indices for independent lifts of the local block maps
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {n : ℕ} (D R : Raw ι K) (P : Blocks n)

abbrev Coord := Fin P.q × ι

abbrev Site (i : Coord (ι := ι) P) := Fin (P.length i.1) → R.site i.2

abbrev Entry := Σ j, Site D P j × Site R P j

def split (x : (R.power n).Index) (j : Coord (ι := ι) P) : Site R P j :=
  fun t => x j.2 (P.pos ⟨j.1,t⟩)

omit [DecidableEq ι] [Fintype ι] in
theorem split_injective : Function.Injective (split R P) := by
  intro x y h
  funext i t
  obtain ⟨⟨j,k⟩, rfl⟩ := P.pos.surjective t
  exact congrFun (congrFun h (j,i)) k

def loc (x : (D.power n).Index) : (Σ j, Site R P j) ↪ Entry D R P where
  toFun z := ⟨z.1, split D P x z.1, z.2⟩
  inj' _ _ h := congrArg (fun k : Entry D R P => (⟨k.1, k.2.2⟩ : Σ j, Site R P j)) h

def address (x : (D.power n).Index) (y : (R.power n).Index) (j : Coord (ι := ι) P) :=
  loc D R P x ⟨j, split R P y j⟩

def action {A : Type*} [CommRing A] (u : Entry D R P → A)
    (v : (R.power n).Index → A) (x : (D.power n).Index) : A :=
  ∑ y, v y * ∏ j, u (address D R P x y j)

theorem act_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (u : Entry D R P → A) (v : (R.power n).Index → A) (x) :
    f (action D R P u v x) = action D R P (f ∘ u) (f ∘ v) x := by
  simp only [action, map_sum, map_mul, map_prod, Function.comp_apply]

def entries (L : ∀ j, Raw.Maps D R (P.length j)) : Entry D R P → 𝓞 K :=
  fun t => L t.1.1 t.1.2 t.2.1 t.2.2

theorem action_eq (L : ∀ j, Raw.Maps D R (P.length j)) (x) :
    action D R P (fun i => (entries D R P L i:K)) (R.power n).val x =
      Raw.response (Raw.assemble P L) x := by
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm]
  congr 1
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  simp only [Raw.assemble, map_prod]
  rfl

/-- Leave the maps on chunks in U unchanged. -/
def hybrid {A : Type*} (orig lifted : Entry D R P → A) (U : Finset (Fin P.q)) : Entry D R P → A :=
  fun t => if t.1.1 ∈ U then orig t else lifted t

def used (U : Finset (Fin P.q)) : ℕ := ∑ j ∈ U, P.length j

theorem used_total : used P Finset.univ = n := by simpa [used] using Fintype.card_congr P.pos

private def kept (U : Finset (Fin P.q)) : Finset (Coord (ι := ι) P) :=
  U ×ˢ Finset.univ

omit [DecidableEq ι] in
private theorem rate_kept (U : Finset (Fin P.q)) (a : ℝ) :
    ∑ j ∈ kept (ι := ι) P U, a * P.length j.1 = a * used P U * Fintype.card ι := by
  simp only [kept, Finset.sum_product, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, used, Nat.cast_sum]
  ring

private theorem rate_all (U : Finset (Fin P.q)) (a b : ℝ) :
    (∑ j : Coord (ι := ι) P, ((if j.1 ∈ U then a else 0) + b) * P.length j.1) =
      (a * used P U + b*n) * Fintype.card ι := by
  have he (j : Coord (ι := ι) P) : j.1 ∈ U ↔ j ∈ kept P U := by simp [kept]
  simp_rw [add_mul, he, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _), rate_kept]
  have ht := rate_kept (ι := ι) P Finset.univ b
  rw [used_total, kept, Finset.univ_product_univ] at ht
  rw [ht]

variable {Ω : Type*} [Fintype Ω] [DecidableEq (Entry D R P)]
    (w : Entry D R P → Mass Ω) (f : Entry D R P → Ω → ℂ) (g : Entry D R P → ℂ)

/-- Only the total length of the original blocks costs input dimensions. -/
theorem action_moment (U : Finset (Fin P.q)) (v : (R.power n).Index → ℂ) (x)
    (hf : ∀ i, ∑ u, ((w i).prob u : ℂ) * f i u = 0)
    {a b c : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ i, ‖g i‖ ≤ Real.exp (a*P.length i.1.1))
    (h₂ : ∀ i j, ‖f i j‖ ≤ Real.exp (b*P.length i.1.1))
    (h₃ : ∀ i, (Fintype.card (R.site i):ℝ) ≤ Real.exp c) :
    (Mass.independent w).moment (fun ω => action D R P
      (hybrid D R P g (fun i => f i (ω i)) U) v x) ≤
      Real.exp (((c+2*a)*used P U + 2*b*n)*Fintype.card ι) * ∑ y, ‖v y‖^2 := by
  classical
  let s := Finset.univ \ kept (ι := ι) P U
  have he (ω : Entry D R P → Ω) (j : Coord (ι := ι) P) (y) :
      mix (split R P) (loc D R P x) s f g ω j y =
        hybrid D R P g (fun i => f i (ω i)) U (address D R P x y j) := by
    change (if j ∈ s then _ else _) = if j.1 ∈ U then _ else _
    simp only [s, kept, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_product, true_and, and_true,
      ite_not, address]
  have hd : ((∏ j ∈ Finset.univ \ s, Fintype.card (Site R P j):ℕ):ℝ) ≤
      Real.exp (c * used P U * Fintype.card ι) := by
    have hdiff : Finset.univ \ s = kept P U := by ext; simp [s]
    rw [Nat.cast_prod, hdiff, ← rate_kept, Real.exp_sum]
    apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro j _
    change (Fintype.card (Fin (P.length j.1) → R.site j.2) : ℝ) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm c, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h₃ _) _
  have ht (ω : Entry D R P → Ω) (y) :
      ‖∏ j, mix (split R P) (loc D R P x) s f g ω j y‖ ≤
      Real.exp ((a*used P U + b*n)*Fintype.card ι) := by
    rw [norm_prod, ←rate_all, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    rw [he]
    let i := address D R P x y j
    change ‖if j.1 ∈ U then g i else f i (ω i)‖ ≤ _
    by_cases hj : j.1 ∈ U
    · rw [if_pos hj, if_pos hj]
      exact (h₁ i).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (Nat.cast_nonneg _)))
    rw [if_neg hj, if_neg hj, zero_add]
    exact h₂ i (ω i)
  have hm := mixed_moment (split R P) (loc D R P x) s w f g (split_injective R P) v hf ht
  simp only [Mass.moment, contract, he] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans_eq ?_
  rw [←Real.exp_nat_mul, ←Real.exp_add]
  congr 1
  ring

end
end ZilberPink.Spectrum.Lift

/-!
## Simultaneous control away from the distinguished embeddings

One draw controls every output, every allowed subset of unchanged
blocks and every nondistinguished extension of a chosen embedding.
The input error may depend on the infinite place of the ground field.
-/

namespace ZilberPink.Spectrum.Lift
open Mass TraceCover NumberField Module
open scoped NumberField
noncomputable section

variable {ι : Type} {K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {n : ℕ} (D R : Raw ι K) (P : Blocks n)

abbrev Outcome (L : Type*) [Field L] [NumberField L] := Fin (finrank ℚ L+1)

omit [NumberField L] in
private theorem choice_count {W : ℝ} (hD : (Fintype.card D.Index:ℝ) ≤ Real.exp W)
    (hL : ((Fintype.card (InfinitePlace K) * finrank K L:ℕ):ℝ) ≤ Real.exp n) :
    (Fintype.card ((InfinitePlace K × Fin (finrank K L)) ×
      ((D.power n).Index × Finset (Fin P.q))):ℝ) ≤ Real.exp ((W+2)*n) := by
  classical
  have hd : (Fintype.card (D.power n).Index:ℝ) ≤ Real.exp ((n:ℝ)*W) := by
    rw [Raw.card_power_index, Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD n
  have ht : (Fintype.card (Finset (Fin P.q)):ℝ) ≤ Real.exp n := by
    simp only [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (2:ℝ)^P.q ≤ Real.exp 1 ^ P.q := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp, Nat.cast_le]
        exact P.count_le
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hL ⊢
  refine (mul_le_mul hL (mul_le_mul hd ht (Nat.cast_nonneg _) (Real.exp_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

variable {b δ : ℝ} (p : Rounding K L b δ) (orig : Entry D R P → K)

def sample (ξ : Entry D R P → Outcome L) (i : Entry D R P) : 𝓞 L :=
  p.draw (P.length i.1.1) (orig i) (ξ i)

theorem simultaneous {W H a c θ : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 ≤ c+2*a)
    (hsmall : ((c+2*a)*θ+2*δ)*Fintype.card ι ≤ 1)
    (hl : ∀ j, p.start ≤ P.length j)
    (hK : ((Fintype.card (InfinitePlace K)*finrank K L:ℕ):ℝ) ≤ Real.exp n)
    (hD : (Fintype.card D.Index:ℝ) ≤ Real.exp W)
    (hR : ∀ j, (Fintype.card (R.site j):ℝ) ≤ Real.exp c)
    (hG : ∀ (v : InfinitePlace K) i, ‖v.embedding (orig i)‖ ≤ Real.exp (a*P.length i.1.1))
    (e : InfinitePlace K → (R.power n).Index → ℂ)
    (he : ∀ v, ∑ y, ‖e v y‖^2 ≤ Real.exp (-(2*H+W+3)*n)) :
    ∃ ξ : Entry D R P → Outcome L, ∀ v i, i ≠ first K L → ∀ U, (used P U:ℝ) ≤ θ*n →
      ∀ x, ‖action D R P (hybrid D R P (v.embedding ∘ orig)
        (fun j => lift L v i (sample D R P p orig ξ j:L)) U) (e v) x‖ ≤ Real.exp (-H*n) := by
  classical
  let w (j : Entry D R P) : Mass (Outcome L) :=
    ⟨p.mass (P.length j.1.1) (orig j), p.nonneg _ _, p.sum _ _⟩
  let f (v : InfinitePlace K) i (j : Entry D R P) (t : Outcome L) :=
    lift L v i (p.draw (P.length j.1.1) (orig j) t:L)
  let I := (InfinitePlace K × Fin (finrank K L)) × ((D.power n).Index × Finset (Fin P.q))
  let X (i : I) (ξ : Entry D R P → Outcome L) := if i.1.2 ≠ first K L ∧ (used P i.2.2:ℝ) ≤ θ*n
    then action D R P (hybrid D R P (i.1.1.embedding ∘ orig)
      (fun j => f i.1.1 i.1.2 j (ξ j)) i.2.2) (e i.1.1) i.2.1 else 0
  have hv (j : I) : (independent w).moment (X j) ≤ Real.exp (-(2*H+W+2)*n) := by
    obtain ⟨⟨v,k⟩,x,U⟩ := j
    by_cases h : k ≠ first K L ∧ (used P U:ℝ) ≤ θ*n
    · have hf (i : Entry D R P) : ∑ u, ((w i).prob u:ℂ) * f v k i u = 0 :=
        (p.mean _ _ v k).trans (if_neg h.1)
      have hm := action_moment D R P w (f v k) (v.embedding ∘ orig) U (e v) x hf hδ (hG v)
        (fun i u => p.other _ (hl _) (orig i) v k h.1 u) hR
      have hh : ((c+2*a)*used P U + 2*δ*n)*Fintype.card ι ≤ (n:ℝ) := by
        linarith only [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) n),
          mul_le_mul_of_nonneg_left h.2 (mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))]
      simp only [X, if_pos h]
      refine hm.trans ((mul_le_mul (Real.exp_le_exp.mpr hh) (he v)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)).trans_eq ?_)
      rw [← Real.exp_add]
      congr 1
      ring
    simpa [X, h, moment] using Real.exp_nonneg (-(2*H+W+2)*n)
  have hsum : ∑ j, (independent w).moment (X j) ≤ Real.exp (-H*n)^2 := by
    have he' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he'
    refine he'.trans ((mul_le_mul_of_nonneg_right (choice_count D P hD hK)
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨ξ, hξ⟩ := (independent w).choose_sample X _ hsum (Real.exp_nonneg _)
  refine ⟨ξ, fun v i hi U hu x => ?_⟩
  simpa only [X, if_pos (And.intro hi hu), f, sample] using hξ ((v,i),x,U)

end
end ZilberPink.Spectrum.Lift
