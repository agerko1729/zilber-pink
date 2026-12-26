import ZilberPink.Spectrum.Segments

/-!
# Rank bound after contracting the extra legs

Group all omitted legs at one new site. Pulling a scalar
functional through a restriction contracts this site before
the elementary coordinate rank bound is applied. See §A5 of
OpenAI's *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι τ : Type} {K : Type*} [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

private theorem unpad (A : Raw ι K) : (A.pad.contract (fun _ => 1)).Same A := by
  refine Raw.same_of_val (fun _ => Equiv.refl _) fun x => ?_
  change (∑ _ : Unit, (1:K) * A.val x) = A.val x
  simp

private theorem contract_factor (X : Raw (Option ι) K) (A C : Tensor ι K)
    (h : pad A ≤ ofRaw X * pad C) :
    ∃ w : X.site none → K, A ≤ ofRaw (X.contract w) * C := by
  revert h
  refine Quotient.inductionOn₂ A C fun U V h => ?_
  rw [mul_comm] at h
  change U.pad.Restr (V.pad.times X) at h
  obtain ⟨w, hw⟩ := h.contract (fun _ => 1)
  refine ⟨fun x => w ((),x), ?_⟩
  rw [mul_comm]
  exact (unpad U).2.trans (hw.trans (Raw.contract_pad_times V X w).1)

omit [Field K] [Fintype ι] in
private theorem retained_card (φ : ι → τ) (hi : Function.Injective φ) (X : Raw τ K) (i : ι) :
    Fintype.card ((Raw.merge (Function.partialInv φ) X).site (some i)) =
      Fintype.card (X.site (φ i)) := by
  let J := {j // Function.partialInv φ j = some i}
  letI : Unique J :=
    ⟨⟨⟨φ i, Function.partialInv_left hi i⟩⟩, fun j =>
      Subtype.ext ((hi.isPartialInv i j.val).mp j.property).symm⟩
  change Fintype.card ((j : J) → X.site j.val) = _
  rw [Fintype.card_pi, Fintype.prod_unique]
  rfl

/-- If the output and a factor of the input occupy only the retained
sites, the dimensions at the other sites do not enter the bound. -/
theorem retained_rank [Nonempty ι] (φ : ι → τ) (hi : Function.Injective φ)
    (X : Raw τ K) (A C : Tensor ι K) (h : place φ A ≤ ofRaw X * place φ C) :
    A ≤ ((∏ i, Fintype.card (X.site (φ i)) : ℕ) : Tensor ι K) * C := by
  let ψ := Function.partialInv φ
  let Y := Raw.merge ψ X
  have he : ψ ∘ φ = some := funext (Function.partialInv_left hi)
  have hb := place_mono ψ h
  rw [place_mul, place_mk, place_comp, place_comp, he, place_some, place_some] at hb
  obtain ⟨w, hw⟩ := contract_factor Y A C hb
  have hc : Fintype.card (Y.contract w).Index = ∏ i, Fintype.card (X.site (φ i)) := by
    change Fintype.card (∀ i, Y.site (some i)) = _
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl (fun i _ => retained_card φ hi X i)
  rw [← hc]
  exact hw.trans (bounded.mul (restricts.mpr (Y.contract w).restr_diagonal) C)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {η : Type*} [Fintype η]

omit [Fintype ι] [DecidableEq ι] in
private theorem hidden_product (φ : ι → τ) (ψ : η → κ → τ) (T : η → Tensor κ K)
    (hd : ∀ j i x, φ i ≠ ψ j x) :
    ∃ Y : Raw τ K, ofRaw Y = ∏ j, place (ψ j) (T j) ∧ ∀ i, Fintype.card (Y.site (φ i)) = 1 := by
  let P (a : Tensor τ K) := ∃ Y : Raw τ K, ofRaw Y = a ∧ ∀ i, Fintype.card (Y.site (φ i)) = 1
  apply Finset.prod_induction _ P
  · rintro _ _ ⟨U, rfl, hu⟩ ⟨V, rfl, hv⟩
    refine ⟨U.times V, rfl, fun i => ?_⟩
    change Fintype.card (U.site (φ i) × V.site (φ i)) = 1
    rw [Fintype.card_prod, hu, hv, mul_one]
  · exact ⟨Raw.one, rfl, fun _ => Fintype.card_unit⟩
  intro j _
  obtain ⟨U, hu⟩ := Quotient.exists_rep (T j)
  refine ⟨Raw.merge (ψ j) U, congrArg (place (ψ j)) hu, fun i => ?_⟩
  letI : IsEmpty {x // ψ j x = φ i} := ⟨fun x => hd j i x.val x.property.symm⟩
  change Fintype.card ((x : {x // ψ j x = φ i}) → U.site x.val) = 1
  exact Fintype.card_unique

/-- A product supported away from the retained sites adds no rank
cost. Only the retained dimensions of the repeated factor count. -/
theorem retained_rank_prod [Nonempty ι] (φ : ι → τ) (hi : Function.Injective φ)
    (X : Raw τ K) (b : ℕ) (ψ : η → κ → τ) (T : η → Tensor κ K)
    (hd : ∀ j i x, φ i ≠ ψ j x) (A C : Tensor ι K)
    (h : place φ A ≤ ofRaw X ^ b * (∏ j, place (ψ j) (T j)) * place φ C) :
    A ≤ ((∏ i, Fintype.card (X.site (φ i)) : ℕ) : Tensor ι K)^b * C := by
  obtain ⟨Y, he, hc⟩ := hidden_product φ ψ T hd
  rw [← he, ← power, ← times] at h
  have ha := retained_rank φ hi ((X.power b).times Y) A C h
  have hs (i : ι) : Fintype.card (((X.power b).times Y).site (φ i)) =
      Fintype.card (X.site (φ i)) ^ b := by
    change Fintype.card ((Fin b → X.site (φ i)) × Y.site (φ i)) = _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hc, mul_one]
  simpa only [hs, Finset.prod_pow, Nat.cast_pow] using ha

open private log_mul_le from ZilberPink.Spectrum.Transport
local notation "Spec" => spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)

/-- A bound at every ordinary point of the retained spectrum. -/
theorem retained_log [Nonempty ι] (φ : ι → τ) (hi : Function.Injective φ)
    (X : Raw τ K) (b : ℕ) (ψ : η → κ → τ) (T : η → Tensor κ K)
    (hd : ∀ j i x, φ i ≠ ψ j x) (A C : Tensor ι K)
    (h : place φ A ≤ ofRaw X ^ b * (∏ j, place (ψ j) (T j)) * place φ C) (p : Spec) :
    Real.log (p.val A) ≤
      b * Real.log ((∏ i, Fintype.card (X.site (φ i)) : ℕ) : ℝ) + Real.log (p.val C) := by
  obtain ⟨f, hf, he⟩ := p.property
  rw [← he]
  have hl := log_mono f hf (retained_rank_prod φ hi X b ψ T hd A C h)
  simpa only [map_pow, map_natCast, Real.log_pow] using hl.trans (log_mul_le f hf _ _)

omit [Fintype η] in
private theorem log_prod_le [Nonempty τ] (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    (s : Finset η) (t : η → Tensor τ K) :
    Real.log (f (∏ j ∈ s, t j)) ≤ ∑ j ∈ s, Real.log (f (t j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (log_mul_le f hf _ _).trans (add_le_add le_rfl ih)

/-- At a point extending the retained price, one can charge the
actual price of each factor. No disjointness is required here. -/
theorem extended_log [Nonempty τ] (φ : ι → τ)
    (X : Raw τ K) (b : ℕ) (ψ : η → κ → τ) (T : η → Tensor κ K) (A C : Tensor ι K)
    (h : place φ A ≤ ofRaw X ^ b * (∏ j, place (ψ j) (T j)) * place φ C) (p : Spec)
    (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) {a W : ℝ} (ha : 0 < a)
    (he : ∀ x, a * Real.log (f (place φ x)) = W * Real.log (p.val x)) :
    W * Real.log (p.val A) ≤ b * (a * Real.log (f (ofRaw X))) +
      (∑ j, a * Real.log (f (place (ψ j) (T j)))) + W * Real.log (p.val C) := by
  have hl := (log_mono f hf h).trans (log_mul_le f hf _ _)
  have hm := (log_mul_le f hf (ofRaw X ^ b) (∏ j, place (ψ j) (T j))).trans
    (add_le_add le_rfl (log_prod_le f hf Finset.univ _))
  have hv := mul_le_mul_of_nonneg_left (hl.trans (add_le_add hm le_rfl)) ha.le
  rwa [mul_add, mul_add, Finset.mul_sum, map_pow, Real.log_pow, mul_left_comm a (b:ℝ), he, he] at hv

end
end ZilberPink.Spectrum.Tensor
