import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import ZilberPink.Spectrum.Normalization

/-!
# Moving one tensor leg

A shared label at the source and destination carries the basis
index of the moved leg. All other legs retain their indices.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]

namespace Raw
open private eval_left from ZilberPink.Spectrum.Restriction

theorem merge_binary (p q : τ) :
    (merge (fun b : Bool => if b then q else p) (diagonal 2 : Raw Bool K)).Same (wire p q) := by
  let f := fun b : Bool => if b then q else p
  have h := merge_shared (K := K) f
  have hi : Finset.univ.image f = {p, q} := by
    ext i
    simp [f, eq_comm, or_comm]
  rw [hi] at h
  have h' := shared_wire (K := K) p q
  exact ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem transport (A : Raw ι K) (f g : ι → τ) (p : ι) (h : ∀ i ≠ p, f i = g i) :
    (merge g A).Restr ((merge f A).times
      (merge (fun b : Bool => if b then g p else f p) (diagonal (Fintype.card (A.site p))))) := by
  classical
  let n := Fintype.card (A.site p)
  let e : A.site p ≃ Fin n := Fintype.equivFin _
  let k := fun b : Bool => if b then g p else f p
  let D := merge k (diagonal n : Raw Bool K)
  let check (j : τ) (x : (merge g A).site j) (y : (merge f A).site j)
      (z : {i // k i = j} → Fin n) :=
    (∀ i ≠ p, ∀ (u : f i = j) (v : g i = j), y ⟨i, u⟩ = x ⟨i, v⟩) ∧
    (∀ u : f p = j, e (y ⟨p, u⟩) = z ⟨false, u⟩) ∧
    (∀ v : g p = j, e (x ⟨p, v⟩) = z ⟨true, v⟩)
  have hc (x y : A.Index) (a : Fin n) :
      (∀ j, check j (fun i => x i) (fun i => y i) (fun _ => a)) ↔ y = x ∧ a = e (x p) := by
    constructor
    · intro H
      have hy : e (y p) = a := (H (f p)).2.1 rfl
      have hx : e (x p) = a := (H (g p)).2.2 rfl
      refine ⟨funext fun i => ?_, hx.symm⟩
      by_cases hi : i = p
      · subst i; exact e.injective (hy.trans hx.symm)
      exact (H (g i)).1 i hi (h i hi) rfl
    · rintro ⟨rfl, rfl⟩ j
      exact ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  let M (j : τ) (x : (merge g A).site j) (y : ((merge f A).times D).site j) :=
    if check j x y.1 y.2 then (1:K) else 0
  refine ⟨M, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := (mergeIndex g A).symm.surjective z
  change A.val x = ((merge f A).times D).eval (fun j => M j (fun i => x i))
  rw [eval_left, ← (mergeIndex f A).symm.sum_comp]
  change A.val x = ∑ y, A.val y * (merge k (diagonal n)).eval
    (fun j b => M j (fun i => x i) (fun i => y i, b))
  simp only [eval_merge_diagonal]
  let C (y : A.Index) (a : Fin n) j := check j (fun i => x i) (fun i => y i) (fun _ => a)
  have he y a : (∀ j, C y a j) ↔ y = x ∧ a = e (x p) := hc _ _ _
  have hh y a : (∏ j, if C y a j then (1:K) else 0) = if y = x ∧ a = e (x p) then 1 else 0 := by
    exact (Fintype.prod_boole (p := C y a)).trans (if_congr (he _ _) rfl rfl)
  change A.val x = ∑ y, A.val y * ∑ a, ∏ j, if C y a j then (1:K) else 0
  simp [hh, ite_and]

end Raw

namespace Tensor

theorem place_binary (p q : τ) :
    place (fun b : Bool => if b then q else p) (2 : Tensor Bool K) = wire p q :=
  eq_iff.mpr (Raw.merge_binary p q)

theorem place_transport (A : Raw ι K) (f g : ι → τ) (p : ι) (h : ∀ i ≠ p, f i = g i) :
    place g (ofRaw A) ≤ place f (ofRaw A) *
      place (fun b : Bool => if b then g p else f p) (Fintype.card (A.site p) : Tensor Bool K) :=
  restricts.mpr (A.transport f g p h)

end Tensor
end
end ZilberPink.Spectrum

/-! ## Bounding a monotone set function along a connected network -/

namespace ZilberPink.Spectrum

variable {ι : Type*} [DecidableEq ι]

theorem spanning_bound (width : Finset ι → ℝ) (d : ι → ι → ℝ)
    (hm : Monotone width) (ho : ∀ p, width {p} = 0)
    (hd : ∀ p q, 0 ≤ d p q) (hs : ∀ p q, d p q = d q p)
    (hi : ∀ s p q, p ∈ s → width (insert q s) ≤ width s + d p q)
    (s : Finset ι) (p : ι) (E : Finset (ι × ι))
    (h : ∀ q ∈ s, Relation.ReflTransGen (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) p q) :
    width s ≤ ∑ e ∈ E, d e.1 e.2 := by
  classical
  have aux (F : Finset (ι × ι)) (t : Finset ι)
      (ha : ∀ v : Finset ι, t ⊆ v → (∀ e ∈ F, e.1 ∈ v ↔ e.2 ∈ v) → s ⊆ v) :
      width s ≤ width t + ∑ e ∈ F, d e.1 e.2 := by
    induction F using Finset.strongInduction generalizing t with
    | H F ih =>
      by_cases ok : ∀ e ∈ F, e.1 ∈ t ↔ e.2 ∈ t
      · exact (hm (ha t (fun _ hx => hx) ok)).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun e _ => hd ..)))
      push Not at ok
      obtain ⟨e, he, hcross⟩ := ok
      let v := insert e.1 (insert e.2 t)
      have hv : width v ≤ width t + d e.1 e.2 := by
        by_cases h₁ : e.1 ∈ t
        · simpa [v, h₁] using hi t e.1 e.2 h₁
        have h₂ : e.2 ∈ t := by tauto
        simpa [v, h₂, hs e.2 e.1] using hi t e.2 e.1 h₂
      have hx := ih _ (Finset.erase_ssubset he) v (by
        intro w hw hh
        apply ha w (fun _ hx => hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
        intro k hk
        by_cases heq : k = e
        · subst k
          exact iff_of_true (hw (by simp [v])) (hw (by simp [v]))
        exact hh k (Finset.mem_erase.mpr ⟨heq, hk⟩))
      refine (hx.trans (add_le_add_left hv _)).trans_eq ?_
      rw [add_assoc, Finset.add_sum_erase F (fun e => d e.1 e.2) he]
  have hb := aux E {p} (by
    intro v hv ht q hq
    have hr := h q hq
    clear hq
    induction hr with
    | refl => exact hv (by simp)
    | tail _ hxy ih =>
      rcases hxy with hxy | hxy
      · exact (ht _ hxy).mp ih
      exact (ht _ hxy).mpr ih)
  simpa only [ho, zero_add] using hb

end ZilberPink.Spectrum

/-!
## The width of a configuration is bounded by any connecting network

Vertices outside the configuration may be used. The only graph
hypothesis is reachability from a common root.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private theorem insert_label {S : Finset ι} {p : ι} (hp : p ∈ S) (q : ι) :
    ofRaw (Raw.shared (insert q S)) ≤ ofRaw (Raw.shared S) * wire (K := K) p q := by
  let g (x : ι) : Option ↥S → ι := fun t => Option.rec x Subtype.val t
  have h (x : ι) : Finset.univ.image (g x) = insert x S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨(_ | t), rfl⟩
      · exact .inl rfl
      · exact .inr t.2
    rintro (rfl | h)
    · exact ⟨none, rfl⟩
    exact ⟨some ⟨y, h⟩, rfl⟩
  let A := Raw.diagonal (K := K) (ι := Option ↥S) 2
  have he (x) : ofRaw (A.merge (g x)) = ofRaw (Raw.shared (insert x S)) := by
    rw [eq_iff.mpr (Raw.merge_shared (g x)), h]
  have hm := restricts.mpr (Raw.transport A (g p) (g q) none (by
    rintro (_|a) ha
    · exact (ha rfl).elim
    rfl))
  rw [times, he, he, Finset.insert_eq_of_mem hp] at hm
  have hn : Fintype.card (A.site none) = 2 := Fintype.card_fin 2
  rw [hn] at hm
  change _ ≤ _ * ofRaw (Raw.merge (fun b : Bool => if b then q else p) (Raw.diagonal 2)) at hm
  rwa [eq_iff.mpr (Raw.merge_binary p q)] at hm

variable [Nonempty ι] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
include hf

theorem width_insert (s : Finset ι) (p q : ι) (hp : p ∈ s) :
    width f (insert q s) ≤ width f s + wireDist f p q := by
  have h : 1 ≤ ofRaw (Raw.shared s : Raw ι K) := by
    rw [← wire_self p, wire, ← eq_iff.mpr (Raw.shared_wire p p)]
    exact restricts.mpr (Raw.shared_mono (by simpa using hp))
  have ha : 1 ≤ f (ofRaw (Raw.shared s)) := by simpa using hf _ _ h
  have hb : 1 ≤ f (wire p q) := by simpa using hf _ _ (one_le_wire p q)
  unfold width wireDist
  rw [← add_div, ← Real.log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne', ← map_mul]
  exact div_le_div_of_nonneg_right (log_mono f hf (insert_label hp q)) (Real.log_pos (by norm_num)).le

theorem width_spanning (s : Finset ι) (p : ι) (E : Finset (ι × ι))
    (h : ∀ q ∈ s, Relation.ReflTransGen (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) p q) :
    width f s ≤ ∑ e ∈ E, wireDist f e.1 e.2 :=
  spanning_bound _ _ (width_mono f hf) (width_singleton f)
    (fun a b => (wireDist_laws f hf a b b).1)
    (fun a b => (wireDist_laws f hf a b b).2.2.1) (width_insert f hf) s p E h

/-- On a line, the spanning path bound matches the diameter bound. -/
theorem width_line (i : ℝ → ι) (a : ℝ) (s : Finset ℝ) (hs : s.Nonempty)
    (h : ∀ x ∈ s, ∀ y ∈ s, wireDist f (i x) (i y) = a * |x-y|) :
    width f (s.image i) = a * (s.max' hs - s.min' hs) := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert x s hx ih =>
    by_cases he : s.Nonempty
    · have hu := (hx _ (s.max'_mem he)).le
      have hl := (hx _ (s.min'_mem he)).le
      rw [Finset.max'_insert _ _ he, Finset.min'_insert _ _ he, max_eq_left hu, min_eq_right hl]
      have ha (y : ℝ) (hy : y ∈ s) := Finset.mem_insert_of_mem (b := x) hy
      have hxi := Finset.mem_insert_self x s
      apply le_antisymm
      · rw [Finset.image_insert]
        refine (width_insert f hf _ _ _ (Finset.mem_image_of_mem i (s.max'_mem he))).trans_eq ?_
        rw [ih he (fun y hy z hz => h _ (ha _ hy) _ (ha _ hz)), h _ (ha _ (s.max'_mem he)) _ hxi,
          abs_of_nonpos (sub_nonpos.mpr hu)]
        ring
      have hd := dist_le_width f hf (Finset.mem_image_of_mem i hxi)
        (Finset.mem_image_of_mem i (ha _ (s.min'_mem he)))
      rwa [h _ hxi _ (ha _ (s.min'_mem he)), abs_of_nonneg (sub_nonneg.mpr hl)] at hd
    have he' := Finset.not_nonempty_iff_eq_empty.mp he
    subst s
    simp [width_singleton]

end
end ZilberPink.Spectrum.Tensor

/-!
## The change of value under moving tensor legs

For each leg the cost is the distance moved times the logarithm
of its dimension. For the zero tensor the two real logarithms
are both zero by Lean's convention.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]
  (F : Tensor τ K →+* ℝ) (hF : MonotoneMap (· ≤ ·) F)
include hF

theorem log_wire_label (a b : τ) (n : ℕ) :
    Real.log (F (place (fun t : Bool => if t then b else a) (n : Tensor Bool K))) =
      wireDist F a b * Real.log n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [place_zero]
  rw [place_nat _ F hF hn, ← width_pair]
  have hh : Finset.univ.image (fun t : Bool => if t then b else a) = {a, b} := by
    ext j
    simp [eq_comm, or_comm]
  rw [hh]

private theorem log_mul_le [Nonempty τ] (x y : Tensor τ K) :
    Real.log (F (x*y)) ≤ Real.log (F x) + Real.log (F y) := by
  rw [map_mul]
  by_cases hx : F x = 0
  · simpa [hx] using log_nonneg F hF y
  by_cases hy : F y = 0
  · simpa [hy] using log_nonneg F hF x
  exact (Real.log_mul hx hy).le

theorem log_transport_one (A : Raw ι K) (f g : ι → τ) (p : ι) (h : ∀ i ≠ p, f i = g i) :
    |Real.log (F (place f (ofRaw A))) - Real.log (F (place g (ofRaw A)))| ≤
      wireDist F (f p) (g p) * Real.log (Fintype.card (A.site p)) := by
  letI : Nonempty τ := ⟨f p⟩
  have step (v w : ι → τ) (he : ∀ i ≠ p, v i = w i) :=
    (log_mono F hF (place_transport A v w p he)).trans (log_mul_le F hF _ _)
  have hu := step f g h
  have hl := step g f (fun i hi => (h i hi).symm)
  rw [log_wire_label F hF] at hu hl
  rw [(wireDist_laws F hF (g p) (f p) (g p)).2.2.1] at hl
  rw [abs_le]
  constructor <;> linarith

theorem log_transport (A : Raw ι K) (f g : ι → τ) :
    |Real.log (F (place f (ofRaw A))) - Real.log (F (place g (ofRaw A)))| ≤
      ∑ i, wireDist F (f i) (g i) * Real.log (Fintype.card (A.site i)) := by
  let L (u : ι → τ) := Real.log (F (place u (ofRaw A)))
  let v (s : Finset ι) (i : ι) := if i ∈ s then g i else f i
  have H (s : Finset ι) : |L f - L (v s)| ≤
      ∑ i ∈ s, wireDist F (f i) (g i) * Real.log (Fintype.card (A.site i)) := by
    induction s using Finset.induction_on with
    | empty => simp [v]
    | insert p s hp ih =>
      have h := log_transport_one F hF A (v s) (v (insert p s)) p (fun i hi => by simp [v, hi])
      rw [show v s p = f p from if_neg hp,
        show v (insert p s) p = g p from if_pos (Finset.mem_insert_self ..)] at h
      rw [Finset.sum_insert hp, add_comm]
      exact (abs_sub_le (L f) (L (v s)) (L (v (insert p s)))).trans (add_le_add ih h)
  simpa [v, L] using H Finset.univ

end
end ZilberPink.Spectrum.Tensor
