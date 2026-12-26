import Mathlib.Data.Fintype.Powerset
import ZilberPink.Spectrum.Normalization
import ZilberPink.Spectrum.Local.Norms

/-!
# The direct sum rule for local prices

In the nth power of a direct sum, group the words by the number
of left positions. Each group is a product of two powers and a
common label for the choices of positions, padded with zeros.
The number of groups grows only linearly in n.

See OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A8 and *The matrix multiplication exponent is nine fourths*, §5.1.
Here the binomial theorem replaces entropy maximization.
-/

namespace ZilberPink.Spectrum.Local
noncomputable section

private def positions {n : ℕ} (w : Fin n → Bool) := Finset.univ.filter fun j => w j = true

private theorem layouts (n k : ℕ) :
    ∃ E : Fin (n.choose k) → Fin k ⊕ Fin (n-k) ≃ Fin n,
      Function.Injective (wordTag ∘ E) ∧
      ∀ w, (positions w).card = k ↔ ∃ t, wordTag (E t) = w := by
  let L : Fin (n.choose k) ≃ {s : Finset (Fin n) // s.card = k} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_finset_len])
  let E (t : Fin (n.choose k)) : Fin k ⊕ Fin (n-k) ≃ Fin n :=
    let a : Fin k ≃ {j // j ∈ (L t).val} := Fintype.equivOfCardEq (by simp [(L t).property])
    let b : Fin (n-k) ≃ {j // j ∉ (L t).val} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl]; simp [(L t).property])
    (a.sumCongr b).trans (Equiv.sumCompl (· ∈ (L t).val))
  have he (t) : positions (wordTag (E t)) = (L t).val := by
    ext j
    simp only [positions,Finset.mem_filter,Finset.mem_univ,true_and,E,wordTag,Equiv.symm_trans_apply]
    by_cases hj : j ∈ (L t).val
    · rw [Equiv.sumCompl_symm_apply_of_pos hj]
      exact iff_of_true rfl hj
    rw [Equiv.sumCompl_symm_apply_of_neg hj]
    exact iff_of_false Bool.false_ne_true hj
  refine ⟨E,fun a b h => L.injective (Subtype.ext ?_),fun w => ⟨?_,?_⟩⟩
  · exact (he a).symm.trans ((congrArg positions h).trans (he b))
  · intro h
    obtain ⟨t,ht⟩ := L.surjective ⟨positions w,h⟩
    refine ⟨t,funext fun i => ?_⟩
    have hm : i ∈ positions (wordTag (E t)) ↔ i ∈ positions w := by rw [he,ht]
    simpa [positions] using hm
  rintro ⟨t,rfl⟩
  rw [he,(L t).property]

variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable (A B : Raw ι K) (i : ι) (n k : ℕ)

private def groupTerm := ((A.power k).times (B.power (n-k))).times (.diagonal (n.choose k))

private def piece := mask ((A.plus B).power n) i (fun w => decide ((positions (Sum.isLeft ∘ w)).card = k))

private theorem piece_apply (x : ((A.plus B).power n).Index) :
    (piece A B i n k).val x =
      if (positions (Sum.isLeft ∘ x i)).card = k then ((A.plus B).power n).val x else 0 := by
  simp only [piece,mask,decide_eq_true_eq]

private theorem sum_piece :
    ((A.plus B).power n).val = ∑ k ∈ Finset.range (n+1),
      (fun x : ((A.plus B).power n).Index => (piece A B i n k).val x) := by
  funext x
  have h : (positions (Sum.isLeft ∘ x i)).card < n+1 := by
    simpa using (positions (Sum.isLeft ∘ x i)).card_le_univ
  simp [Finset.sum_apply,piece_apply,h]

variable [Nonempty ι]

private theorem embedding :
    ∃ e : ∀ j, (groupTerm A B n k).site j ↪ (piece A B i n k).site j,
      (∀ x, (groupTerm A B n k).val x = (piece A B i n k).val (fun j => e j (x j))) ∧
      ∀ x, (piece A B i n k).val x ≠ 0 → ∃ y : (groupTerm A B n k).Index, (fun j => e j (y j)) = x := by
  classical
  obtain ⟨E,hi,hc⟩ := layouts n k
  let e (j : ι) : (groupTerm A B n k).site j ↪ ((A.plus B).power n).site j :=
    ⟨fun t => zipWord (E t.2) t.1.1 t.1.2, fun _ _ h => by
      obtain ⟨h₁,h₂,h₃⟩ := zipWord_unique hi h
      exact Prod.ext (Prod.ext h₂ h₃) h₁⟩
  refine ⟨e,fun x => ?_,fun y hy => ?_⟩
  · let a : (A.power k).Index := fun j => (x j).1.1
    let b : (B.power (n-k)).Index := fun j => (x j).1.2
    let t : ι → Fin (n.choose k) := fun j => (x j).2
    let y : ((A.plus B).power n).Index := fun j => zipWord (E (t j)) (a j) (b j)
    have hp (j) : Sum.isLeft ∘ y j = wordTag (E (t j)) := tag_zipWord _ _ _
    change (A.power k).val a * (B.power (n-k)).val b *
      (∑ s, if (fun _ => s) = t then 1 else 0) = (piece A B i n k).val y
    rw [piece_apply,if_pos ((hc _).mpr ⟨t i,(hp i).symm⟩)]
    by_cases ht : ∀ j,t j = t i
    · have he : y = Raw.zipIndex (E (t i)) a b := funext fun j => by simp only [y,Raw.zipIndex,ht j]
      have hh (s) : (fun _ => s) = t ↔ s = t i :=
        ⟨fun h => congrFun h i,fun h => funext fun j => h.trans (ht j).symm⟩
      rw [he,Raw.val_zip]
      simp [hh]
    obtain ⟨j,hj⟩ := not_forall.mp ht
    have ho : Sum.isLeft ∘ y j ≠ Sum.isLeft ∘ y i := by rw [hp,hp]; exact fun h => hj (hi h)
    have hh (s) : (fun _ => s) ≠ t := fun h => hj ((congrFun h j).symm.trans (congrFun h i))
    rw [Raw.val_off ho]
    simp [hh]
  change ((A.plus B).power n).Index at y
  have hk : (positions (Sum.isLeft ∘ y i)).card = k := by
    by_contra! h
    exact hy ((piece_apply A B i n k y).trans (if_neg h))
  rw [piece_apply,if_pos hk] at hy
  obtain ⟨t,ht⟩ := (hc _).mp hk
  have hw (j) : Sum.isLeft ∘ y j = wordTag (E t) := by
    rw [ht]
    exact not_not.mp fun h => hy (Raw.val_off h)
  obtain ⟨a,b,he⟩ := Raw.exists_zipIndex hw
  exact ⟨fun j => ((a j,b j),t),he.symm⟩

open private le_of_linear_factor sum_le_linear from ZilberPink.Spectrum.Normalization in
/-- When the common labels have positive exponent, raising a price to
the reciprocal power makes it additive for direct sums. -/
theorem direct_price (Ψ : Raw ι K → ℝ) (hn : ∀ T, 0 ≤ Ψ T)
    (hm : ∀ T U, Ψ (T.times U) = Ψ T * Ψ U)
    (hs : ∀ (T : Raw ι K) (v w : T.Index → K),
      Ψ {T with val := v+w} ≤ Ψ {T with val := v} + Ψ {T with val := w})
    (hp : ∀ T i b, Ψ (mask T i b) ≤ Ψ T)
    (hpad : ∀ (T U : Raw ι K) (e : ∀ i, T.site i ↪ U.site i),
      (∀ x, T.val x = U.val (fun i => e i (x i))) →
      (∀ x, U.val x ≠ 0 → ∃ y : T.Index, (fun i => e i (y i)) = x) → Ψ T = Ψ U)
    {u : ℝ} (hu : 0 < u) (hd : ∀ k : ℕ, 0 < k → Ψ (.diagonal k) = (k : ℝ)^u)
    (A B : Raw ι K) :
    Ψ (A.plus B)^u⁻¹ = Ψ A^u⁻¹ + Ψ B^u⁻¹ := by
  have hr {T U : Raw ι K} (h : T.Relabel U) : Ψ T = Ψ U := by
    obtain ⟨e,he⟩ := h
    exact hpad T U (fun j => (e j).toEmbedding) he fun x _ =>
      ⟨fun j => (e j).symm (x j),funext fun j => (e j).apply_symm_apply _⟩
  have ho : Ψ .one = 1 := by
    have h₁ : Ψ (.diagonal 1) = 1 := by simpa using hd 1 Nat.zero_lt_one
    have h := hr (Raw.Relabel.times_one (.diagonal 1))
    rwa [hm,h₁,one_mul] at h
  have hpow (T : Raw ι K) (n : ℕ) : Ψ (T.power n) = (Ψ T)^n := by
    induction n with
    | zero => rw [hr (Raw.Relabel.power_zero T),ho,pow_zero]
    | succ n ih => rw [hr (Raw.Relabel.power_succ T n),hm,ih,pow_succ]
  have hsum (T : Raw ι K) (v : ℕ → T.Index → K) (n : ℕ) :
      Ψ {T with val := ∑ j ∈ Finset.range (n+1), v j} ≤
        ∑ j ∈ Finset.range (n+1), Ψ {T with val := v j} := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ _ (n+1)]
      exact (hs T _ _).trans (add_le_add_left ih _)
  let i := Classical.arbitrary ι
  let a := Ψ A^u⁻¹
  let b := Ψ B^u⁻¹
  have ha : 0 ≤ a := Real.rpow_nonneg (hn _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (hn _) _
  let v (n k : ℕ) : ℝ := a^k * b^(n-k) * n.choose k
  have hv (n k) : 0 ≤ v n k := mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (Nat.cast_nonneg _)
  have he (n k) (hk : k ∈ Finset.range (n+1)) : Ψ (piece A B i n k) = v n k ^ u := by
    obtain ⟨e,h₁,h₂⟩ := embedding A B i n k
    have hc : 0 < n.choose k := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [← hpad _ _ e h₁ h₂,groupTerm,hm,hm,hpow,hpow,hd _ hc]
    unfold v
    rw [Real.mul_rpow (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (Nat.cast_nonneg _),
      Real.mul_rpow (pow_nonneg ha _) (pow_nonneg hb _),
      ← Real.rpow_pow_comm ha, ← Real.rpow_pow_comm hb,
      show a ^ u = _ from Real.rpow_inv_rpow (hn A) hu.ne',
      show b ^ u = _ from Real.rpow_inv_rpow (hn B) hu.ne']
  have hex (n : ℕ) : (a+b)^n = ∑ k ∈ Finset.range (n+1), v n k := add_pow a b n
  change Ψ (A.plus B)^u⁻¹ = a+b
  have hc := Real.rpow_nonneg (hn (A.plus B)) u⁻¹
  have hab := add_nonneg ha hb
  apply le_antisymm
  · rw [← Real.rpow_le_rpow_iff hc hab hu,Real.rpow_inv_rpow (hn _) hu.ne']
    refine le_of_linear_factor (C := 1) (Real.rpow_nonneg hab _) fun n => ?_
    have hl := hsum ((A.plus B).power n) (fun k x => (piece A B i n k).val x) n
    rw [← sum_piece, hpow] at hl
    refine hl.trans (sum_le_linear fun k hk => ?_)
    change Ψ (piece A B i n k) ≤ _
    rw [he n k hk,Real.rpow_pow_comm hab,hex]
    exact Real.rpow_le_rpow (hv _ _) (Finset.single_le_sum (fun l _ => hv n l) hk) hu.le
  refine le_of_linear_factor (C := 1) hc fun n => ?_
  rw [hex,Real.rpow_pow_comm (hn _),← hpow]
  refine sum_le_linear fun k hk => ?_
  rw [← Real.rpow_rpow_inv (hv n k) hu.ne', ← he n k hk]
  exact Real.rpow_le_rpow (hn _) (hp _ _ _) (inv_nonneg.mpr hu.le)

end
end ZilberPink.Spectrum.Local
