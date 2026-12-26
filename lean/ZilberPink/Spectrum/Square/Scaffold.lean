import ZilberPink.Spectrum.Boundary.Discard
import ZilberPink.Spectrum.Local.Places

/-!
# Products of shared labels

Use exactly the sites in each support as the legs of its diagonal.
The label set at a site outside this support has cardinality one.
-/

namespace ZilberPink.Spectrum.Scaffold
open Tensor NumberField
open private Raw.packed Raw.packed_eq from ZilberPink.Spectrum.Boundary.Types
open private LocalNorm.norm_packed from ZilberPink.Spectrum.Boundary.Discard
noncomputable section
variable {τ : Type} [Fintype τ] [DecidableEq τ] (K : Type*) [Field K]
    (q : ℕ) (S : Finset τ)

def label : Raw τ K := Raw.merge (fun i : S => i.val) (Raw.diagonal q)

private theorem price_label (hq : 0 < q) (hs : S.Nonempty)
    (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    0 < f (ofRaw (label K q S)) ∧ Real.log (f (ofRaw (label K q S))) = width f S * Real.log q := by
  letI : Nonempty ↥S := hs.coe_sort
  let φ : S → τ := Subtype.val
  have he : Finset.univ.image φ = S := by ext; simp [φ]
  change 0 < f (place φ q) ∧ Real.log (f (place φ q)) = _
  constructor
  · have h : (1 : Tensor ↥S K) ≤ q := by simpa using (Tensor.bounded (K:=K) (ι:=↥S)).nat (show 1 ≤ q from hq)
    have h' := hf _ _ (place_mono φ h)
    rw [place_one,map_one] at h'
    exact zero_lt_one.trans_le h'
  rw [place_nat φ f hf hq,he]

omit [Fintype τ] in
private theorem label_size (i : τ) :
    Fintype.card ((label K q S).site i) = if i ∈ S then q else 1 := by
  let J := {j : S // j.val = i}
  change Fintype.card (J → Fin q) = _
  rw [Fintype.card_fun,Fintype.card_fin]
  by_cases h : i ∈ S
  · letI : Unique J := ⟨⟨⟨⟨i,h⟩,rfl⟩⟩,fun j => Subtype.ext (Subtype.ext j.2)⟩
    simp only [if_pos h,Fintype.card_unique,pow_one]
  letI : IsEmpty J := ⟨fun j => h (j.2 ▸ j.1.2)⟩
  simp only [if_neg h,Fintype.card_eq_zero,pow_zero]

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]

omit [DecidableEq σ] in
private theorem diagonal_const (a : Fin q) : (Raw.diagonal q : Raw σ K).val (fun _ => a) = 1 := by
  classical
  have he (b : Fin q) : (fun _ : σ => b) = (fun _ => a) ↔ b = a :=
    ⟨fun h => congrFun h (Classical.arbitrary σ),fun h => by rw [h]⟩
  simp [Raw.diagonal,he]

omit [DecidableEq σ] in
private theorem diagonal_binary (x : (Raw.diagonal q : Raw σ K).Index) :
    (Raw.diagonal q : Raw σ K).val x = 0 ∨ (Raw.diagonal q : Raw σ K).val x = 1 := by
  classical
  by_cases h : ∃ a : Fin q, (fun _ => a) = x
  · obtain ⟨a,rfl⟩ := h
    exact .inr (diagonal_const K q a)
  left
  push Not at h
  change ∑ j : Fin q, (if (fun _ => j) = x then (1:K) else 0) = 0
  exact Finset.sum_eq_zero fun j _ => if_neg (h j)

private theorem diagonal_arch (v : K →+* ℂ) :
    (LocalNorm.archimedean v).norm (Raw.diagonal q : Raw σ K) = Real.sqrt q := by
  classical
  let A : Raw σ K := Raw.diagonal q
  have he (x : A.Index) : ‖v (A.val x)‖^2 = (v (A.val x)).re := by
    rcases diagonal_binary K q x with h | h <;> rw [h] <;> simp
  have hq : ∑ x, A.val x = (q:K) := by
    simpa [Raw.eval] using Raw.eval_diagonal (ι:=σ) q (fun _ _ => (1:K))
  change Real.sqrt (∑ x, ‖v (A.val x)‖^2) = _
  simp only [he,← Complex.re_sum,← map_sum,hq,map_natCast,Complex.natCast_re]

private theorem label_norm [NumberField K] [Scaling K] (hq : 0 < q) (hs : S.Nonempty)
    (w : Places K) : (Scaled.placesNorm w).norm (label K q S) ≤ q := by
  letI : Nonempty ↥S := hs.coe_sort
  have h : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  rcases w with v | v
  · rw [Scaled.placesNorm,label,LocalNorm.archimedean_merge,diagonal_arch]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith only [h]⟩
  rw [Scaled.placesNorm,label,LocalNorm.maximum_merge]
  refine LocalNorm.maximum_le _ _ (Nat.cast_nonneg _) fun x => ?_
  rcases diagonal_binary K q x with e | e
  · rw [e,map_zero]; exact Nat.cast_nonneg _
  rwa [e,map_one]

variable {β : Type} [Fintype β] (s : β → Finset τ)

def labels : Raw τ K := Raw.packed (fun j => label K q (s ((Fintype.equivFin β).symm j)))

theorem labels_price (hq : 0 < q) (hs : ∀ i, (s i).Nonempty)
    (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (ofRaw (labels K q s))) = (∑ i, width f (s i)) * Real.log q := by
  rw [labels,Raw.packed_eq,map_prod,← (Fintype.equivFin β).prod_comp]
  simp only [Equiv.symm_apply_apply]
  have hp i := price_label K q (s i) hq (hs i) f hf
  rw [Real.log_prod (fun i _ => (hp i).1.ne'),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (hp i).2

omit [Fintype τ] in
theorem labels_size (i : τ) :
    Fintype.card ((labels K q s).site i) = ∏ j, if i ∈ s j then q else 1 := by
  change Fintype.card (∀ j, (label K q (s ((Fintype.equivFin β).symm j))).site i) = _
  rw [Fintype.card_pi,← (Fintype.equivFin β).prod_comp]
  simp only [Equiv.symm_apply_apply,label_size]

omit [Fintype τ] in
theorem labels_one (hq : 0 < q) (hs : ∀ i, (s i).Nonempty) : ∃ x, (labels K q s).val x = 1 := by
  let a : Fin q := ⟨0,hq⟩
  refine ⟨fun _ _ _ => a,?_⟩
  change ∏ j, (Raw.diagonal q : Raw ↥(s ((Fintype.equivFin β).symm j)) K).val (fun _ => a) = 1
  apply Finset.prod_eq_one
  intro j _
  letI : Nonempty ↥(s ((Fintype.equivFin β).symm j)) := (hs _).coe_sort
  exact diagonal_const K q a

omit [Fintype τ] in
theorem labels_integral (hs : ∀ i, (s i).Nonempty) (x : (labels K q s).Index) :
    ∃ a : 𝓞 K, (labels K q s).val x = (a:K) := by
  let e := (Fintype.equivFin β).symm
  let g j := (label K q (s (e j))).val (fun i => x i j)
  have h j : ∃ a : 𝓞 K, g j = (a:K) := by
    letI : Nonempty ↥(s (e j)) := (hs _).coe_sort
    rcases diagonal_binary K q (σ:=↥(s (e j))) (fun i => x i.val j ⟨i,rfl⟩) with hh | hh
    · exact ⟨0,hh⟩
    exact ⟨1,hh⟩
  choose a ha using h
  refine ⟨∏ j, a j,?_⟩
  change ∏ j, g j = algebraMap (𝓞 K) K (∏ j, a j)
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => ha j

theorem labels_norm [NumberField K] [Scaling K] (hq : 0 < q) (hs : ∀ i, (s i).Nonempty)
    (v : Places K) :
    0 ≤ Real.log ((Scaled.placesNorm v).norm (labels K q s)) ∧
    Real.log ((Scaled.placesNorm v).norm (labels K q s)) ≤ Fintype.card β * Real.log q := by
  let F : LocalNorm τ K := Scaled.placesNorm v
  obtain ⟨x,hx⟩ := labels_one K q s hq hs
  have hf : 1 ≤ F.norm (labels K q s) := by simpa only [hx,map_one] using F.entry_le _ x
  refine ⟨Real.log_nonneg hf,?_⟩
  rw [← Real.log_pow]
  refine Real.log_le_log (zero_lt_one.trans_le hf) ?_
  rw [labels,LocalNorm.norm_packed]
  calc
    _ ≤ ∏ _ : Fin (Fintype.card β), (q:ℝ) := Finset.prod_le_prod (fun _ _ => F.nonneg _)
      (fun _ _ => label_norm K q _ hq (hs _) v)
    _ = _ := by simp

end
end ZilberPink.Spectrum.Scaffold

/-!
## Shared labels along the lines of the square

The hidden sites form the full grid of mesh 1/J, where J = (k+1)².
They are separate from the retained sites even when their locations
coincide. Consecutive pieces overlap at their common endpoint.
Each jump to a retained anchor has its own label.
-/

namespace ZilberPink.Spectrum.Scaffold
open Tensor NumberField Filter
noncomputable section

def size (k : ℕ) := (k+1)^2
abbrev Coord (k : ℕ) := Fin (size k + 1)
abbrev Grid (k : ℕ) := Coord k × Coord k
abbrev Sites (ι : Type) (k : ℕ) := ι ⊕ Grid k
abbrev Line (k : ℕ) := Bool × Coord k
abbrev Piece (k : ℕ) := Fin (k+1) ⊕ Bool
abbrev Anchor (ι : Type) (k : ℕ) := Line k → Bool → ι

variable {ι : Type} {k : ℕ}

def point (l : Line k) (i : Coord k) : Grid k :=
  if l.1 then (l.2,i) else (i,l.2)

def endpoint (k : ℕ) (b : Bool) : Coord k :=
  if b then Fin.last (size k) else 0

def step (j : Fin (k+1)) (i : Fin (k+2)) : Coord k :=
  ⟨j.val*(k+1)+i.val,by
    have h := Nat.mul_le_mul_right (k+1) (show j.val ≤ k by omega)
    unfold size
    nlinarith only [h,i.isLt]⟩

theorem step_start (k : ℕ) : step (0 : Fin (k+1)) 0 = endpoint k false := by
  apply Fin.ext
  simp [step,endpoint]

theorem step_end (k : ℕ) : step (Fin.last k) (Fin.last (k+1)) = endpoint k true := by
  apply Fin.ext
  change k*(k+1)+(k+1) = (k+1)^2
  ring

theorem step_joint (j : Fin k) : step j.castSucc (Fin.last (k+1)) = step j.succ 0 := by
  apply Fin.ext
  change j.val*(k+1)+(k+1) = (j.val+1)*(k+1)+0
  ring

theorem step_covers (i : Coord k) : ∃ (j : Fin (k+1)) (t : Fin (k+2)), step j t = i := by
  by_cases h : i.val = size k
  · exact ⟨Fin.last k,Fin.last (k+1),(step_end k).trans (Fin.ext h.symm)⟩
  have hj : i.val / (k+1) < k+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [← pow_two]
    change i.val < size k
    omega
  have ht : i.val % (k+1) < k+2 := lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  refine ⟨⟨_,hj⟩,⟨_,ht⟩,Fin.ext ?_⟩
  change i.val / (k+1) * (k+1) + i.val % (k+1) = i.val
  rw [mul_comm,Nat.div_add_mod]

variable [DecidableEq ι] (a : Anchor ι k)

def support (l : Line k) : Piece k → Finset (Sites ι k)
  | .inl j => Finset.univ.image (fun i => Sum.inr (point l (step j i)))
  | .inr b => {Sum.inl (a l b),Sum.inr (point l (endpoint k b))}

theorem support_nonempty (l : Line k) (j : Piece k) : (support a l j).Nonempty := by
  cases j with
  | inl j => exact Finset.univ_nonempty.image _
  | inr b => exact ⟨_,Finset.mem_insert_self _ _⟩

variable (K : Type*) [Field K] (q : ℕ)

def raw : Raw (Sites ι k) K := labels K q (fun p : Line k × Piece k => support a p.1 p.2)

theorem one_entry (hq : 0 < q) : ∃ x, (raw a K q).val x = 1 :=
  labels_one K q _ hq (fun p => support_nonempty a p.1 p.2)

theorem integral (x : (raw a K q).Index) : ∃ z : 𝓞 K, (raw a K q).val x = (z:K) :=
  labels_integral K q (fun p : Line k × Piece k => support a p.1 p.2) (fun p => support_nonempty a p.1 p.2) x

variable [Fintype ι]

theorem nonzero (hq : 0 < q) : ofRaw (raw a K q) ≠ 0 := by
  obtain ⟨x,hx⟩ := one_entry a K q hq
  exact (nonzero_iff _).mpr ⟨x,hx.trans_ne one_ne_zero⟩

theorem price (hq : 0 < q) (f : Tensor (Sites ι k) K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (ofRaw (raw a K q))) =
      (∑ l : Line k, ∑ j : Piece k, width f (support a l j)) * Real.log q := by
  rw [raw,labels_price K q (fun p : Line k × Piece k => support a p.1 p.2) hq (fun p => support_nonempty a p.1 p.2) _ hf,Fintype.sum_prod_type]

theorem retained_card :
    (∏ i : ι, Fintype.card ((raw a K q).site (.inl i))) = q^(4*(size k+1)) := by
  have h (l : Line k) : (∏ j : Piece k, ∏ i : ι, if Sum.inl i ∈ support a l j then q else 1) = q^2 := by
    rw [Fintype.prod_sum_type]
    simp [support,pow_two]
  have hh (i : ι) : Fintype.card ((raw a K q).site (.inl i)) =
      ∏ p : Line k × Piece k, if Sum.inl i ∈ support a p.1 p.2 then q else 1 :=
    labels_size K q (fun p : Line k × Piece k => support a p.1 p.2) (.inl i)
  simp_rw [hh]
  rw [Finset.prod_comm,Fintype.prod_prod_type]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,←pow_mul]
  congr 1
  ring

theorem retained_bound :
    Real.log (∏ i : ι, Fintype.card ((raw a K q).site (.inl i)) : ℕ) ≤ (size k:ℝ)*(8*Real.log q) := by
  rw [retained_card,Nat.cast_pow,Real.log_pow]
  have hs : (1:ℝ) ≤ size k := Nat.one_le_cast.mpr (show 0 < size k by unfold size; positivity)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs (Real.log_natCast_nonneg q)]

private theorem piece_count (k : ℕ) :
    (Fintype.card (Line k × Piece k):ℝ) ≤ 12*size k*(k+1) := by
  have hs : (1:ℝ) ≤ size k := Nat.one_le_cast.mpr (show 0 < size k by unfold size; positivity)
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  push_cast
  calc
    _ ≤ (4*(size k:ℝ)) * (3*(k+1)) := by
      exact mul_le_mul (by linarith only [hs]) (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
        (by positivity) (by positivity)
    _ = _ := by ring

/-- The bound is uniform in the place and in the choices of retained anchors. -/
theorem norm_small [NumberField K] [Scaling K] (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (a : Anchor ι k) (v : Places K),
      0 ≤ Real.log ((Scaled.placesNorm v).norm (raw a K q)) ∧
      Real.log ((Scaled.placesNorm v).norm (raw a K q)) ≤ ε*(size k:ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (12*Real.log q / ε)
  filter_upwards [eventually_ge_atTop N] with k hk a v
  have h := labels_norm K q (fun p : Line k × Piece k => support a p.1 p.2) hq
    (fun p => support_nonempty a p.1 p.2) v
  have hc : 12*Real.log q ≤ ε*((k:ℝ)+1) := by
    have hk' := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith only [hk',hε]
  refine ⟨h.1,h.2.trans ?_⟩
  calc
    _ ≤ 12*(size k:ℝ)*(k+1)*Real.log q := mul_le_mul_of_nonneg_right (piece_count k) (Real.log_natCast_nonneg q)
    _ = (12*Real.log q)*((size k:ℝ)*(k+1)) := by ring
    _ ≤ (ε*(k+1))*((size k:ℝ)*(k+1)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by simp only [size,Nat.cast_pow,Nat.cast_add,Nat.cast_one]; ring

end
end ZilberPink.Spectrum.Scaffold
