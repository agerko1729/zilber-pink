import ZilberPink.Spectrum.Gathering.Copy
import ZilberPink.Spectrum.Homogeneity

/-!
# Tensors encoded by local records

Sum one basis tensor per message. A local relabeling may identify
messages, so the array counts them with multiplicity. Injectivity
at each leg gives the reverse restriction to a shared label.

See the copying and decoding arguments in OpenAI, *Arithmetic
tensor geometry*.
-/

namespace ZilberPink.Spectrum.Code
open private Raw.sum_image from ZilberPink.Spectrum.Restriction
open private Raw.push_labels from ZilberPink.Spectrum.Grouping
noncomputable section
variable (K : Type*) [Field K] {ι τ α : Type} [Fintype α] {D E : ι → Type}
  [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

open Classical in
def array (b : α → ∀ j, D j) : Raw ι K :=
  ⟨D, fun x => ∑ t, if b t = x then 1 else 0⟩

def group (f : ι → τ) (b : α → ∀ j, D j) (t : α) (k : τ) (j : {j // f j = k}) :=
  b t j

variable [Fintype ι] [DecidableEq ι]

theorem eval (b : α → ∀ j, D j) (l : ∀ j, D j → K) :
    (array K b).eval l = ∑ t, ∏ j, l j (b t j) := by
  classical
  letI := Classical.decEq (∀ j, D j)
  let g (x : ∀ j, D j) := ∏ j, l j (x j)
  change ∑ x, g x * (∑ t, if b t = x then 1 else 0) = _
  rw [Raw.sum_image]
  simp only [mul_one]
  rfl

theorem merge [Fintype τ] [DecidableEq τ] (f : ι → τ) (b : α → ∀ j, D j) :
    (Raw.merge f (array K b)).Same (array K (group f b)) := by
  classical
  let e := Raw.mergeIndex f (array K b)
  refine Raw.same_of_val (fun _ => Equiv.refl _) fun x => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : b t = e x ↔ e.symm (b t) = x := e.symm_apply_eq.symm
  letI (p : Prop) := Classical.propDecidable p
  exact if_congr h rfl rfl

theorem transform (b : α → ∀ j, D j) (c : α → ∀ j, E j)
    (p : ∀ j, D j → E j) (he : ∀ t j, p j (b t j) = c t j) :
    (array K c).Restr (array K b) := by
  refine Raw.push_labels p fun l => ?_
  rw [eval, eval]
  simp only [he]

theorem rank_bound (b : α → ∀ j, D j) :
    (array K b).Restr (Raw.diagonal (Fintype.card α)) := by
  let e := Fintype.equivFin α
  refine Raw.push_labels (fun j t => b (e.symm t) j) fun l => ?_
  rw [eval, Raw.eval_diagonal]
  exact (e.symm.sum_comp (fun t => ∏ j, l j (b t j))).symm

/-- Select the unique local label of each message. -/
theorem decode (b : α → ∀ j, D j) (hi : ∀ j, Function.Injective (fun t => b t j)) :
    (Raw.diagonal (Fintype.card α)).Restr (array K b) := by
  classical
  letI := Classical.decEq (∀ j, D j)
  let e := Fintype.equivFin α
  refine Raw.restr_of_val (fun j t => b (e.symm t) j) fun x => ?_
  change (∑ t, if (fun _ => t) = x then (1:K) else 0) =
    ∑ t, if b t = (fun j => b (e.symm (x j)) j) then 1 else 0
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : (fun _ => e t) = x ↔ b t = fun j => b (e.symm (x j)) j := by
    simp only [funext_iff, (hi _).eq_iff, Equiv.eq_symm_apply]
  simp only [h]

variable (b : α → ι → Fin 2) (S : Finset ι) (a : ↥S) (y : ι)

omit [Fintype ι] [DecidableEq ι] in
theorem reads (hb : ∀ t (j : ↥S), b t j = b t a) :
    Copy.Consistent (array K b) S a (fun _ v => v) := by
  classical
  intro x hx
  have he : ∃ t, b t = x := by
    by_contra! h
    exact hx (by simp [array, h])
  obtain ⟨t,rfl⟩ := he
  exact hb t

/-- Keep the copied bit at the target and the old bit everywhere else. -/
theorem update :
    (array K (fun t => Function.update (b t) y (b t a))).Restr
      (Copy.copied (array K b) S a y (fun _ v => v)) := by
  classical
  let c t j := (b t j, Raw.label {y} (b t a) j)
  have hc : (array K c).Restr (Copy.copied (array K b) S a y (fun _ v => v)) := by
    refine Raw.restr_of_val (fun _ v => v) fun x => ?_
    let z j := (x j).1
    let P := (fun j => (x j).2) = Raw.label {y} (z a)
    have ht (t : α) : c t = x ↔ P ∧ b t = z := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      rintro ⟨hp,hz⟩
      funext j
      unfold c
      rw [hz, ← hp]
      rfl
    change (array K c).val x = if P then (array K b).val z else 0
    by_cases hp : P
    · rw [if_pos hp]
      letI (p : Prop) := Classical.propDecidable p
      exact Finset.sum_congr rfl fun t _ => if_congr ((ht t).trans (and_iff_right hp)) rfl rfl
    rw [if_neg hp]
    exact Finset.sum_eq_zero fun t _ => if_neg fun h => hp ((ht t).mp h).1
  refine (transform K c _ (fun j v => if j = y then v.2 else v.1) ?_).trans hc
  intro t j
  by_cases h : j = y
  · subst j
    simp [c, Raw.label]
  simp [h, c]

end
end ZilberPink.Spectrum.Code

/-!
## Prices of arrays described by records

Prices in this calculation are measured in bits. Compatibility
permits grouping legs at the same position before applying local
maps. The copying inequality charges only the change in width.
-/

namespace ZilberPink.Spectrum.Code
noncomputable section
open Tensor
variable {ι κ τ α : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    [Fintype τ] [DecidableEq τ] [Nontrivial τ] [Fintype α]
    {D : ι → Type} [∀ j, Fintype (D j)]
    {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    {m : OrderKind} (F : SpectralFamily K m W) (hw : ∀ C, 0 ≤ W C)

def price (p : ι → ℂ) (b : α → ∀ j, D j) : ℝ :=
  F.prices (Config.of p) (ofRaw (array K b)) / Real.log 2

private theorem log_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

include hw in
theorem price_le (p : ι → ℂ) {A B : Raw ι K} (h : A.Restr B) :
    F.prices (Config.of p) (ofRaw A) ≤ F.prices (Config.of p) (ofRaw B) :=
  mul_le_mul_of_nonneg_left
    (log_mono _ (fun _ _ he => F.mono (Config.of p) _ _ (m.of_le he)) (restricts.mpr h))
    (hw (Config.of p))

theorem price_group (f : ι → κ) (p : κ → ℂ) (b : α → ∀ j, D j) :
    price F (p ∘ f) b = price F p (group f b) := by
  have he := F.compatible (Config.of (p ∘ f)) (Config.of p) f rfl (ofRaw (array K b))
  rw [place_mk, eq_iff.mpr (merge K f b)] at he
  exact congrArg (· / Real.log 2) he

theorem shared_price (f : ι → κ) (p : κ → ℂ) :
    F.prices (Config.of p) (ofRaw (Raw.shared (Finset.univ.image f))) =
      W (Config.of (p ∘ f)) * Real.log 2 := by
  have he := F.compatible (Config.of (p ∘ f)) (Config.of p) f rfl (ofRaw (Raw.diagonal 2))
  rw [place_mk, eq_iff.mpr (Raw.merge_shared f), Tensor.diagonal, map_natCast, Nat.cast_ofNat] at he
  exact he.symm

private theorem diagonal_price (p : ι → ℂ) (d : ℕ) :
    F.prices (Config.of p) (ofRaw (Raw.diagonal (2^d))) =
      d * W (Config.of p) * Real.log 2 := by
  rw [Tensor.diagonal, Nat.cast_pow, Nat.cast_ofNat, SpectralFamily.prices,
    map_pow, map_ofNat, Real.log_pow]
  ring

include hw

theorem upper (p : ι → ℂ) (b : α → ∀ j, D j) (d : ℕ) (h : Fintype.card α = 2^d) :
    price F p b ≤ d * W (Config.of p) := by
  apply (div_le_iff₀ log_pos).mpr
  rw [← diagonal_price F, ← h]
  exact price_le F hw p (rank_bound K b)

theorem lower (p : ι → ℂ) (b : α → ∀ j, D j) (d : ℕ)
    (h : Fintype.card α = 2^d) (hi : ∀ j, Function.Injective (fun t => b t j)) :
    d * W (Config.of p) ≤ price F p b := by
  apply (le_div_iff₀ log_pos).mpr
  rw [← diagonal_price F, ← h]
  exact price_le F hw p (decode K b hi)

theorem decrease (p : ι → ℂ) (b : α → ∀ j, D j) {A : ι → Type} [∀ j, Fintype (A j)]
    (c : α → ∀ j, A j) (q : ∀ j, D j → A j) (he : ∀ t j, q j (b t j) = c t j) :
    price F p c ≤ price F p b :=
  div_le_div_of_nonneg_right (price_le F hw p (transform K b c q he)) log_pos.le

theorem copy (p : ι → ℂ) (b : α → ι → Fin 2) (f : κ → ι) (i : κ) (y : ι)
    (hb : ∀ t k, b t (f k) = b t (f i)) :
    price F p (fun t => Function.update (b t) y (b t (f i))) ≤ price F p b +
      (W (Config.of (p ∘ Option.rec y f)) - W (Config.of (p ∘ f))) := by
  classical
  let S := Finset.univ.image f
  let a : ↥S := ⟨f i, by simp [S]⟩
  let C := Config.of p
  have hm : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (m.of_le h)
  have hc := reads K b S a (fun t j => by
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp j.property
    rw [← he]
    exact hb t k)
  have h := mul_le_mul_of_nonneg_left
    (Copy.copied_log _ S a y _ hc (F.eval C) hm) (hw C)
  rw [mul_add, mul_add] at h
  change F.prices C _ + F.prices C (ofRaw (Raw.shared S)) ≤
    F.prices C _ + F.prices C (ofRaw (Raw.shared (insert y S))) at h
  have he : insert y S = Finset.univ.image (Option.rec y f : Option κ → ι) := by
    ext v
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨k,rfl⟩)
      · exact ⟨none,rfl⟩
      exact ⟨some k,rfl⟩
    rintro ⟨(_ | k),rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨k,rfl⟩
  have hu := price_le F hw p (update K b S a y)
  rw [he, shared_price F f, shared_price F (Option.rec y f)] at h
  unfold price
  rw [div_le_iff₀ log_pos, add_mul, div_mul_cancel₀ _ log_pos.ne', sub_mul]
  dsimp only [a, C] at h hu
  linarith only [h, hu]

end
end ZilberPink.Spectrum.Code

/-!
## Gathering bits from consistent readers

In the gathering argument of OpenAI, *Arithmetic tensor geometry*,
each column of the source records carries a common bit. Copy it
to selected targets one at a time, keeping every reader available.
At the end forget the readers.
-/

namespace ZilberPink.Spectrum.Code
noncomputable section
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype α]

def source (b : α → κ → Fin 2) (t : α) (v : ι × κ) := b t v.2

def dest (b : α → κ → Fin 2) (s : Finset (ι × κ)) (t : α) (v : ι × κ) :=
  if v ∈ s then b t v.2 else 0

/-- Increase in the width of one column upon adjoining this target. -/
def charge (W : Config ℂ → ℝ) (p q : ι × κ → ℂ) (v : ι × κ) :=
  W (Config.of (Option.rec (q v) (fun i => p (i,v.2)) : Option ι → ℂ)) -
    W (Config.of (fun i => p (i,v.2)))

variable {K : Type*} [Field K] [NumberField K] {m : OrderKind} {W : Config ℂ → ℝ}

theorem gather_records (F : SpectralFamily K m W) (hw : ∀ C, 0 ≤ W C)
    (b : α → κ → Fin 2) (p q : ι × κ → ℂ) (s : Finset (ι × κ)) :
    price F q (dest b s) ≤ price F p (source b) + ∑ v ∈ s, charge W p q v := by
  let left (v : ι × κ) := (false,v)
  let right (v : ι × κ) := (true,v)
  let pos (x : Bool × (ι × κ)) := if x.1 then q x.2 else p x.2
  let stage (u : Finset (ι × κ)) t (x : Bool × (ι × κ)) :=
    if x.1 then dest b u t x.2 else source b t x.2
  have start : price F pos (stage ∅) ≤ price F p (source b) := by
    rw [show p = pos ∘ left from rfl, price_group]
    refine decrease F hw pos _ _ (fun x z => if h : left x.2 = x then z ⟨x.2,h⟩ else 0) ?_
    rintro t ⟨_ | _,v⟩ <;> simp [left, stage, dest, group]
  have step (u : Finset (ι × κ)) (v : ι × κ) :
      price F pos (stage (insert v u)) ≤ price F pos (stage u) + charge W p q v := by
    let read (i : ι) := left (i,v.2)
    have h := copy F hw pos (stage u) read v.1 (right v) (fun _ _ => rfl)
    have he : (fun t => Function.update (stage u t) (right v) (stage u t (read v.1))) =
        stage (insert v u) := by
      funext t x
      by_cases hx : x = right v
      · subst x
        simp [stage, right, read, left, dest, source]
      rw [Function.update_of_ne hx]
      obtain ⟨_ | _,w⟩ := x
      · rfl
      have hv : w ≠ v := fun e => hx (congrArg right e)
      simp [stage, dest, hv]
    have hp : pos ∘ Option.rec (right v) read =
        (Option.rec (q v) (fun i => p (i,v.2)) : Option ι → ℂ) := by
      funext i
      cases i <;> rfl
    rw [he, hp] at h
    exact h
  have finish : price F q (dest b s) ≤ price F pos (stage s) := by
    rw [show q = pos ∘ right from rfl, price_group]
    refine decrease F hw pos _ _ (fun _ z _ => z) fun t x => ?_
    funext j
    obtain ⟨v,rfl⟩ := j
    rfl
  refine finish.trans ?_
  clear finish
  induction s using Finset.induction with
  | empty => simpa using start
  | insert v s hv ih =>
    rw [Finset.sum_insert hv]
    linarith only [step s v, ih]

end
end ZilberPink.Spectrum.Code
