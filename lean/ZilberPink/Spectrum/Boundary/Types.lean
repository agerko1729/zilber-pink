import ZilberPink.Spectrum.Splitting
import ZilberPink.Spectrum.Normalization
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Products of different tensors on the positions of one power

We prescribe a format for each factor but leave the entries free.
All reindexings take whole chunks to whole chunks.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private def packed {q : ℕ} (A : Fin q → Raw ι K) : Raw ι K :=
  ⟨fun i => ∀ j, (A j).site i, fun x => ∏ j, (A j).val (fun i => x i j)⟩

private theorem packed_eq {q : ℕ} (A : Fin q → Raw ι K) :
    Tensor.ofRaw (packed A) = ∏ j, Tensor.ofRaw (A j) := by
  induction q with
  | zero =>
    have h : (packed A).Same one := by
      refine same_of_val (fun i => Equiv.ofUnique (∀ j, (A j).site i) Unit) fun x => ?_
      simp [packed, one]
    rw [Tensor.eq_iff.mpr h, Tensor.one, Fin.prod_univ_zero]
  | succ q ih =>
    have h : (packed A).Same ((A 0).times (packed (fun i : Fin q => A i.succ))) := by
      refine same_of_val (fun i => (Fin.consEquiv (fun j => (A j).site i)).symm) fun x => ?_
      exact Fin.prod_univ_succ _
    rw [Tensor.eq_iff.mpr h, Tensor.times, ih, Fin.prod_univ_succ]

variable {σ : Type*} (D : Raw ι K) (l : σ → ℕ)
    (A : ∀ k, (D.power (l k)).Index → K)

def chunk (k : σ) : Raw ι K := ⟨(D.power (l k)).site, A k⟩

variable {q n : ℕ} (a : Fin q → σ) (E : (Σ j : Fin q, Fin (l (a j))) ≃ Fin n)

def chunkVal (x : (D.power n).Index) : K :=
  ∏ j, A (a j) (fun i u => x i (E ⟨j,u⟩))

theorem chunkVal_class :
    Tensor.ofRaw ⟨(D.power n).site, chunkVal D l A a E⟩ =
      ∏ j, Tensor.ofRaw (chunk D l A (a j)) := by
  rw [← packed_eq]
  apply Tensor.eq_iff.mpr
  let e (i : ι) : (Fin n → D.site i) ≃ (∀ j, Fin (l (a j)) → D.site i) :=
    { toFun := fun x j u => x (E ⟨j,u⟩)
      invFun := fun y k => y (E.symm k).1 (E.symm k).2
      left_inv := fun x => by ext k; simp
      right_inv := fun y => by
        let z (u : Σ j, Fin (l (a j))) := y u.1 u.2
        ext j t
        exact congrArg z (E.symm_apply_apply ⟨j,t⟩) }
  exact same_of_val e fun _ => rfl

end
end ZilberPink.Spectrum.Raw

/-!
## Grouping the terms in a power by their type

An entrywise sum of two arrays expands into words. A type records
the number of positions occupied by the second array. All words
of one type have the same restriction class.
-/

namespace ZilberPink.Spectrum.Raw
open Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Field K]
  (A : Raw ι K) (e z : A.Index → K) (l : ℕ)

private def typeWord (s : Finset (Fin l)) (x : (A.power l).Index) :=
  ∏ j, (if j ∈ s then z else e) (fun t => x t j)

def typeSum (i : ℕ) : (A.power l).Index → K :=
  ∑ s ∈ Finset.univ.powersetCard i, typeWord A e z l s

theorem typeSum_apply (i : ℕ) (x : (A.power l).Index) :
    typeSum A e z l i x = ∑ s ∈ (Finset.univ : Finset (Fin l)).powersetCard i,
      ∏ j, (if j ∈ s then z else e) (fun t => x t j) := by
  rw [typeSum,Finset.sum_apply]
  rfl

private theorem split_prod {M : Type*} [CommMonoid M] (s : Finset (Fin l)) (u v : Fin l → M) :
    (∏ j, if j ∈ s then u j else v j) = (∏ j ∈ s, u j) * ∏ j ∈ Finset.univ \ s, v j := by
  rw [Finset.prod_ite,Finset.filter_mem_eq_of_subset (Finset.subset_univ s),Finset.sdiff_eq_filter]

theorem sum_typeSum :
    (∑ i ∈ Finset.range (l+1), typeSum A e z l i) = ({A with val := e+z}.power l).val := by
  have h (s : Finset (Fin l)) (_ : s ∈ Finset.univ.powerset) : s.card ∈ Finset.range (l+1) := by
    simpa using s.card_le_univ
  simp only [typeSum,Finset.powersetCard_eq_filter,Finset.sum_fiberwise_of_maps_to h]
  funext x
  let u (j) := z (fun t => x t j)
  let v (j) := e (fun t => x t j)
  change _ = ∏ j, (v j + u j)
  simp_rw [add_comm (v _) (u _)]
  rw [Finset.sum_apply,Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← split_prod]
  exact Finset.prod_congr rfl fun j _ => by split <;> rfl

variable [Fintype ι] [DecidableEq ι]

private theorem typeWord_eq (s : Finset (Fin l)) :
    ofRaw {A.power l with val := typeWord A e z l s} =
      ofRaw {A with val := e}^(l-s.card) * ofRaw {A with val := z}^s.card := by
  let T (j) := {A with val := if j ∈ s then z else e}
  change ofRaw (packed T) = _
  rw [packed_eq]
  have he (j) : ofRaw (T j) = if j ∈ s then ofRaw {A with val := z} else ofRaw {A with val := e} := by
    unfold T
    split <;> rfl
  simp_rw [he]
  rw [split_prod,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ s),
    Finset.card_fin,mul_comm]

variable [Nonempty ι]

private theorem sum_restricts {α : Type*} (s : Finset α) (w : α → A.Index → K) :
    ofRaw {A with val := ∑ j ∈ s,w j} ≤ ∑ j ∈ s,ofRaw {A with val := w j} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [eq_iff.mpr ({A with val := 0}.zero_iff.mpr (fun _ => rfl)),Tensor.zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine le_trans ?_ (Tensor.bounded.add₂ (le_refl _) ih)
    exact Tensor.restricts.mpr (restr_of_sum (fun _ => id) (fun _ => id) (fun _ => rfl))

/-- Restriction from the given number of direct copies, even if some terms vanish. -/
theorem typeSum_le (i : ℕ) :
    ofRaw {A.power l with val := typeSum A e z l i} ≤
      (l.choose i : Tensor ι K) * ofRaw {A with val := e}^(l-i) * ofRaw {A with val := z}^i := by
  refine (sum_restricts (A.power l) _ (typeWord A e z l)).trans_eq ?_
  have he (s : Finset (Fin l)) (hs : s ∈ Finset.univ.powersetCard i) :
      ofRaw {A.power l with val := typeWord A e z l s} =
        ofRaw {A with val := e}^(l-i) * ofRaw {A with val := z}^i := by
    rw [typeWord_eq,(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,Finset.card_fin,nsmul_eq_mul,mul_assoc]

/-- A placed spectral bound on the type sum. The inequality also
holds at zero with Lean's convention for the logarithm. -/
theorem typeSum_log (i : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (φ : ι → τ) (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (place φ (ofRaw {A.power l with val := typeSum A e z l i}))) ≤
      l * width f (Finset.univ.image φ) * Real.log 2 +
      (l-i : ℕ) * Real.log (f (place φ (ofRaw {A with val := e}))) +
      i * Real.log (f (place φ (ofRaw {A with val := z}))) := by
  let g := f.toMonoidWithZeroHom.comp (placement φ)
  let P (x : Tensor ι K) := Real.log (g x)
  have hp (x : Tensor ι K) : 0 ≤ P x := log_nonneg f hf _
  have hm : Monotone P := fun _ _ h => log_mono f hf (place_mono φ h)
  have hu (x y : Tensor ι K) : P (x*y) ≤ P x + P y := by
    unfold P
    rw [map_mul]
    by_cases hx : g x = 0
    · rw [hx,zero_mul,Real.log_zero,zero_add]; exact hp y
    by_cases hy : g y = 0
    · rw [hy,mul_zero,Real.log_zero,add_zero]; exact hp x
    rw [Real.log_mul hx hy]
  have hw (x : Tensor ι K) (n : ℕ) : P (x^n) = n * P x := by simp only [P,map_pow,Real.log_pow]
  have hd : P (l.choose i) ≤ l * width f (Finset.univ.image φ) * Real.log 2 := by
    refine (hm (Tensor.bounded.nat (Nat.choose_le_two_pow l i))).trans_eq ?_
    change Real.log (f (place φ (↑(2^l:ℕ)))) = _
    rw [place_nat φ f hf (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    ring
  let E := ofRaw {A with val := e}
  let Z := ofRaw {A with val := z}
  calc
    _ ≤ P (l.choose i * E^(l-i) * Z^i) := hm (typeSum_le A e z l i)
    _ ≤ P (l.choose i * E^(l-i)) + P (Z^i) := hu _ _
    _ ≤ P (l.choose i) + P (E^(l-i)) + P (Z^i) := add_le_add_left (hu _ _) _
    _ ≤ _ := by rw [hw,hw]; exact add_le_add_left (add_le_add_left hd _) _

/-- Components of multiplicity zero may have arbitrary bounds, including negative ones. -/
theorem typeSum_bound (i : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (φ : ι → τ) (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    {a w e₀ z₀ : ℝ} {J : ℕ} (ha : 0 ≤ a) (hJ : 0 < J)
    (hw : J * (a * width f (Finset.univ.image φ)) ≤ w)
    (he : ofRaw {A with val := e} ≠ 0 → J * (a * Real.log (f (place φ (ofRaw {A with val := e})))) ≤ e₀)
    (hz : ofRaw {A with val := z} ≠ 0 → J * (a * Real.log (f (place φ (ofRaw {A with val := z})))) ≤ z₀)
    (ht : ofRaw {A.power l with val := typeSum A e z l i} ≠ 0) :
    a * Real.log (f (place φ (ofRaw {A.power l with val := typeSum A e z l i}))) ≤
      (l * w * Real.log 2 + (l-i : ℕ)*e₀ + i*z₀) / J := by
  let E := ofRaw {A with val := e}
  let Z := ofRaw {A with val := z}
  let L (x : Tensor ι K) := Real.log (f (place φ x))
  have hprod : (l.choose i : Tensor ι K) * E^(l-i) * Z^i ≠ 0 := fun h =>
    ht (le_antisymm ((typeSum_le A e z l i).trans_eq h) (Tensor.bounded.zero _))
  have hcomponent (T : Tensor ι K) (n : ℕ) (b : ℝ) (hn : T^n ≠ 0)
      (hb : T ≠ 0 → J * (a * L T) ≤ b) : n * (J * (a * L T)) ≤ n * b := by
    by_cases h : n = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hb (fun h' => hn (by rw [h',zero_pow h]))) (Nat.cast_nonneg _)
  have he' := hcomponent E (l-i) _ (right_ne_zero_of_mul (left_ne_zero_of_mul hprod)) he
  have hz' := hcomponent Z i _ (right_ne_zero_of_mul hprod) hz
  have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg l))
    (Real.log_pos one_lt_two).le
  apply (le_div_iff₀ (Nat.cast_pos.mpr hJ)).mpr
  calc
    _ ≤ a * (l * width f (Finset.univ.image φ) * Real.log 2 + (l-i : ℕ)*L E + i*L Z) * J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (typeSum_log A e z l i φ f hf) ha) (Nat.cast_nonneg _)
    _ = l * (J * (a * width f (Finset.univ.image φ))) * Real.log 2 +
      (l-i : ℕ) * (J * (a * L E)) + i * (J * (a * L Z)) := by ring
    _ ≤ _ := add_le_add (add_le_add hw' he') hz'

end
end ZilberPink.Spectrum.Raw

namespace ZilberPink.Spectrum.Tensor
variable {ι τ : Type} {K β : Type*} [Field K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Fintype β] {κ : β → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] [∀ j, Nonempty (κ j)]

/-- A nonzero output requires every factor of its supply to be nonzero. -/
theorem nonzero_of_placed_product (φ : ι → τ) (ψ : ∀ j, κ j → τ) (T : ∀ j, Tensor (κ j) K)
    {A : Tensor ι K} {X Y : Tensor τ K} (hA : A ≠ 0)
    (h : place φ A ≤ X * (∏ j, place (ψ j) (T j)) * Y) : ∀ j, T j ≠ 0 := by
  intro j hj
  have he : (∏ j, place (ψ j) (T j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj,place_zero])
  rw [he,mul_zero,zero_mul] at h
  have hl := (place_mono φ (bounded.one hA)).trans h
  rw [place_one] at hl
  have hn : (1 : Tensor τ K) ≠ 0 := (nonzero_iff Raw.one).mpr ⟨fun _ => (),one_ne_zero⟩
  exact hn (le_antisymm hl (bounded.zero _))

end ZilberPink.Spectrum.Tensor
