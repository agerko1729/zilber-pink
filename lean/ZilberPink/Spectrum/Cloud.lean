import ZilberPink.Spectrum.Star
import ZilberPink.ThermalColumns

/-!
# A count sector with distributed column labels

The row index is at the hub. Each leaf carries the entire flag word
and its own component of each column index. Only synchronized flag
words contribute. At any field embedding these entries recover the
matrix sector with its single column index.
-/

namespace ZilberPink.Spectrum.Raw
open Thermal Thermal.Matrices
noncomputable section
variable {κ : Type} [Fintype κ] [Nonempty κ] {K : Type*} [Field K] {p q d l : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
  (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (c : Counts p l)

def cloud : Raw (Option κ) K where
  site := Option.rec (Fin p → Matrices.Index q d) (fun i => Word p l × (Fin p → D i))
  finite := Option.rec (inferInstanceAs (Fintype (Fin p → Matrices.Index q d)))
    (fun i => inferInstanceAs (Fintype (Word p l × (Fin p → D i))))
  val x :=
    let w := (x (some (Classical.arbitrary κ))).1
    if (∀ i, (x (some i)).1 = w) ∧ count w = c then
      ∏ k, T (x none k) (w k, e (fun i => (x (some i)).2 k))
    else 0

theorem cloud_eval (σ : K →+* ℂ) (x : (cloud D e T c).Index)
    (w : Word p l) (h : ∀ i, (x (some i)).1 = w) :
    σ ((cloud D e T c).val x) =
      sector (T.map σ) c (x none) (fun k => (w k, e (fun i => (x (some i)).2 k))) := by
  simp [cloud, h, sector, projection, Thermal.power, apply_ite σ]

theorem cloud_off (x : (cloud D e T c).Index) (h : ¬ ∃ w, ∀ i, (x (some i)).1 = w) :
    (cloud D e T c).val x = 0 := by
  exact if_neg (fun hp => h ⟨_, hp.1⟩)

theorem cloud_nonzero_iff [DecidableEq κ] (σ : K →+* ℂ) :
    Tensor.ofRaw (cloud D e T c) ≠ 0 ↔ sector (T.map σ) c ≠ 0 := by
  rw [Tensor.nonzero_iff]
  constructor
  · rintro ⟨x, hx⟩ ht
    by_cases hw : ∃ w, ∀ i, (x (some i)).1 = w
    · obtain ⟨w, hw⟩ := hw
      have h := cloud_eval D e T c σ x w hw
      rw [ht] at h
      exact hx (σ.injective (h.trans σ.map_zero.symm))
    exact hx (cloud_off D e T c x hw)
  intro ht
  by_contra! hz
  apply ht
  ext a b
  let w := fun k => (b k).1
  let x : (cloud D e T c).Index := Option.rec a (fun i => (w, fun k => e.symm (b k).2 i))
  have h := cloud_eval D e T c σ x w (fun _ => rfl)
  rw [hz, map_zero] at h
  have he : (fun k => (w k, e (fun i => (x (some i)).2 k))) = b := by
    funext k
    change ((b k).1, e (e.symm (b k).2)) = b k
    rw [e.apply_symm_apply]
  rw [he] at h
  exact h.symm

end
end ZilberPink.Spectrum.Raw

/-!
## The diagonal and star inside a pivot sector

Enumerate all words with the chosen row counts. Use their pivot
images as the synchronized leaf flags and retain each leaf's
independent label. Projection to these entries realizes a common
label of dimension equal to the multiplicity, times a star.
-/

namespace ZilberPink.Spectrum.Raw
open Thermal Thermal.Matrices
noncomputable section
variable {κ : Type} {K : Type*} [Field K] {p q d l : ℕ}

open Classical in
private theorem diagonal_at [Fintype κ] (o : κ) {N : ℕ} (u : Option κ → Fin N) :
    (diagonal N : Raw (Option κ) K).val u =
      if (∀ i, u (some i) = u (some o)) ∧ u none = u (some o) then 1 else 0 := by
  change (∑ j, if (fun _ => j) = u then (1 : K) else 0) = _
  rw [Fintype.sum_eq_single (u (some o))]
  · congr 1
    apply propext
    constructor
    · exact fun h => ⟨fun i => (congrFun h (some i)).symm, (congrFun h none).symm⟩
    rintro ⟨h₁, h₂⟩
    funext i
    cases i with
    | none => exact h₂.symm
    | some j => exact (h₁ j).symm
  intro j hj
  exact if_neg fun h => hj (congrFun h (some o))

variable (D : κ → Type) (e : (∀ i, D i) ≃ Fin d)
  (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K)
  (σ : K →+* ℂ) (P : Pivots (T.map σ))

open Classical in
private theorem pivot_product (u v : Word p q) (a b : ∀ i, Fin p → D i) :
    (∏ k, T (u k, e (fun i => a i k)) (P.label (v k), e (fun i => b i k))) =
      if u = v ∧ ∀ i, a i = b i then 1 else 0 := by
  let A := fun k => (u k, e (fun i => a i k))
  let B := fun k => (v k, e (fun i => b i k))
  have h k : T (A k) (P.label (v k), (B k).2) = if A k = B k then 1 else 0 := by
    apply σ.injective
    simpa [apply_ite σ, Matrix.one_apply, B] using P.entry (A k) (B k)
  have he : (∀ k, A k = B k) ↔ u = v ∧ ∀ i, a i = b i := by
    simp only [A, B, Prod.mk.injEq, e.injective.eq_iff, funext_iff, forall_and]
    exact and_congr_right fun _ => forall_comm
  change (∏ k, T (A k) (P.label (v k), (B k).2)) = _
  simp only [h, Fintype.prod_boole, he]

/-- Each pivot word selects distinct coordinates at every site. -/
theorem cloud_pivot_embedding [Fintype κ] [DecidableEq κ] [Nonempty κ] [∀ i, Fintype (D i)] (v : Word p q) :
    let X : Raw (Option κ) K := (diagonal (multiplicity (count v))).times (star (fun i => Fin p → D i))
    let Y := cloud D e T (count (P.label ∘ v))
    ∃ b : ∀ i, X.site i ↪ Y.site i, ∀ x, X.val x = Y.val (fun i => b i (x i)) := by
  classical
  let S := Finset.univ.filter (fun w : Word p q => count w = count v)
  let N := Thermal.multiplicity (count v)
  let w : Fin N → Word p q := fun j => (S.equivFin.symm j).val
  have hw : Function.Injective w := Subtype.val_injective.comp S.equivFin.symm.injective
  let flag := fun j => P.label ∘ w j
  have hc j : count (flag j) = count (P.label ∘ v) :=
    (count_labels_eq P _ _).mpr (Finset.mem_filter.mp (S.equivFin.symm j).property).2
  have hi : Function.Injective flag := fun _ _ h =>
    hw (funext fun k => P.label.injective (congrFun h k))
  let A : Raw (Option κ) K := (diagonal N).times (star (fun i => Fin p → D i))
  let B := cloud D e T (count (P.label ∘ v))
  let f : ∀ i, A.site i → B.site i := Option.rec
    (fun z k => (w z.1 k, e (fun i => z.2 i k))) (fun _ z => (flag z.1, z.2))
  have hf (i) : Function.Injective (f i) := by
    cases i with
    | none =>
      intro a b h
      refine Prod.ext (hw (funext fun k => congrArg Prod.fst (congrFun h k))) ?_
      funext i k
      exact congrFun (e.injective (congrArg Prod.snd (congrFun h k))) i
    | some i =>
      intro a b h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (hi (congrArg Prod.fst h)) h₂
  refine ⟨fun i => ⟨f i, hf i⟩, fun x => ?_⟩
  let u : Option κ → Fin N := fun i => (x i).1
  let a : ∀ i, Fin p → D i := (x none).2
  let b : ∀ i, Fin p → D i := fun i => (x (some i)).2
  let o := Classical.arbitrary κ
  let j := u (some o)
  change (diagonal N : Raw (Option κ) K).val u * (star (fun i => Fin p → D i)).val _ = _
  change _ = if (∀ i, flag (u (some i)) = flag j) ∧ count (flag j) = count (P.label ∘ v) then
      ∏ k, T (w (u none) k, e (fun i => a i k)) (P.label (w j k), e (fun i => b i k))
    else 0
  rw [diagonal_at o, pivot_product D e T σ P]
  simp only [hi.eq_iff, hw.eq_iff, hc, and_true, j, ite_and, ite_mul, one_mul, zero_mul, star, a, b]
  split_ifs <;> rfl

theorem cloud_pivot [Fintype κ] [DecidableEq κ] [Nonempty κ] [∀ i, Fintype (D i)] (v : Word p q) :
    ((diagonal (multiplicity (count v))).times (star (fun i => Fin p → D i))).Restr
      (cloud D e T (count (P.label ∘ v))) := by
  obtain ⟨b,hb⟩ := cloud_pivot_embedding D e T σ P v
  exact restr_of_val (fun i => b i) hb

end
end ZilberPink.Spectrum.Raw

/-!
## Joining two count sectors

Concatenate the row and leaf words. At one leaf project onto the
prescribed counts in both subwords. The other leaves carry the
same flags whenever the joined entry is nonzero.
-/

namespace ZilberPink.Spectrum
open Thermal Thermal.Matrices
noncomputable section
variable {n m l : ℕ}

def countsJoin (c : Counts n l) (b : Counts m l) : Counts (n+m) l :=
  fun j => ⟨(c j).val + (b j).val, by omega⟩

theorem score_join (s : Fin l → ℝ) (c : Counts n l) (b : Counts m l) :
    score s (countsJoin c b) = score s c + score s b := by
  simp only [score, countsJoin, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem count_append (v : Word n l) (w : Word m l) :
    count (Fin.append v w) = countsJoin (count v) (count w) := by
  funext j
  apply Fin.ext
  simpa [count, countsJoin] using Fin.sum_univ_add (fun i => if Fin.append v w i = j then (1 : ℕ) else 0)

private theorem append_eq {v v' : Word n l} {w w' : Word m l} :
    Fin.append v w = Fin.append v' w' ↔ v = v' ∧ w = w' := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd m i),
      funext fun j => by simpa using congrFun h (Fin.natAdd n j)⟩
  rintro ⟨rfl, rfl⟩
  rfl

namespace Raw
variable {κ : Type} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K]

private theorem restr_mask {A B : Raw κ K} (f : ∀ i, A.site i → B.site i)
    (k : κ) (V : A.site k → K) (h : ∀ x, A.val x = V (x k) * B.val (fun i => f i (x i))) :
    A.Restr B := by
  classical
  let v : ∀ i, A.site i → K := Function.update (fun _ _ => 1) k V
  refine ⟨fun i a b => v i a * (if b = f i a then 1 else 0), fun x => ?_⟩
  have hv : ∏ i, v i (x i) = V (x k) := by
    rw [Fintype.prod_eq_single k]
    · simp [v]
    intro i hi
    simp [v, hi]
  simp only [Finset.prod_mul_distrib, hv, mul_assoc, ← Finset.mul_sum]
  exact (h x).trans (congrArg (V (x k) * ·) (B.eval_delta _).symm)

variable [Nonempty κ] {q d : ℕ} (D : κ → Type) [∀ i, Fintype (D i)]
  (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K)

theorem cloud_join (c : Counts n l) (b : Counts m l) :
    ((cloud D e T c).times (cloud D e T b)).Restr (cloud D e T (countsJoin c b)) := by
  let A := (cloud D e T c).times (cloud D e T b)
  let B := cloud D e T (countsJoin c b)
  let f : ∀ i, A.site i → B.site i := Option.rec (fun z => Fin.append z.1 z.2)
    (fun _ z => (Fin.append z.1.1 z.2.1, Fin.append z.1.2 z.2.2))
  let o := Classical.arbitrary κ
  let V : A.site (some o) → K := fun z => if count z.1.1 = c ∧ count z.2.1 = b then 1 else 0
  refine restr_mask f (some o) V fun x => ?_
  let u : κ → Word n l := fun i => (x (some i)).1.1
  let v : κ → Word m l := fun i => (x (some i)).2.1
  let a : ∀ i, Fin n → D i := fun i => (x (some i)).1.2
  let h : ∀ i, Fin m → D i := fun i => (x (some i)).2.2
  let z : Fin n → Matrices.Index q d := (x none).1
  let y : Fin m → Matrices.Index q d := (x none).2
  change
    (if (∀ i, u i = u o) ∧ count (u o) = c then ∏ k, T (z k) (u o k, e (fun i => a i k)) else 0) *
    (if (∀ i, v i = v o) ∧ count (v o) = b then ∏ k, T (y k) (v o k, e (fun i => h i k)) else 0) =
    (if count (u o) = c ∧ count (v o) = b then 1 else 0) *
      (if (∀ i, Fin.append (u i) (v i) = Fin.append (u o) (v o)) ∧
          count (Fin.append (u o) (v o)) = countsJoin c b then
        ∏ k, T (Fin.append z y k) (Fin.append (u o) (v o) k, e (fun i => Fin.append (a i) (h i) k))
       else 0)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, append_eq, forall_and, count_append]
  by_cases hc : count (u o) = c
  · by_cases hb : count (v o) = b
    · rw [ite_mul]
      simp [hc, hb, ite_and, mul_ite]
    simp [hb]
  simp [hc]

end Raw
end
end ZilberPink.Spectrum

/-! ## Separating the flag and ordinary indices of a sector -/

namespace ZilberPink.Spectrum.Raw
open Thermal Thermal.Matrices
noncomputable section
variable {κ : Type} [Fintype κ] [Nonempty κ] {K : Type*} [Field K] {p q d l : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
  (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (c : Counts p l)

def splitCloud : Raw (Bool × Option κ) K where
  site
    | (true, none) => Word p q
    | (false, none) => Word p d
    | (true, some _) => Word p l
    | (false, some i) => Fin p → D i
  finite
    | (true, none) => inferInstanceAs (Fintype (Word p q))
    | (false, none) => inferInstanceAs (Fintype (Word p d))
    | (true, some _) => inferInstanceAs (Fintype (Word p l))
    | (false, some i) => inferInstanceAs (Fintype (Fin p → D i))
  val x := (cloud D e T c).val (Option.rec (fun k => (x (true, none) k, x (false, none) k))
    (fun i => (x (true, some i), x (false, some i))))

theorem place_splitCloud [DecidableEq κ] :
    Tensor.place Prod.snd (Tensor.ofRaw (splitCloud D e T c)) = Tensor.ofRaw (cloud D e T c) := by
  let X := splitCloud D e T c
  let A := cloud D e T c
  apply Tensor.eq_iff.mpr
  change (merge Prod.snd X).Same A
  constructor
  · let join : ∀ j, (merge Prod.snd X).site j → A.site j
      | none, x => fun k => (x ⟨(true, none), rfl⟩ k, x ⟨(false, none), rfl⟩ k)
      | some i, x => (x ⟨(true, some i), rfl⟩, x ⟨(false, some i), rfl⟩)
    exact restr_of_val join fun _ => rfl
  let split : ∀ j, A.site j.2 → X.site j
    | (true, none), x => fun k => (x k).1
    | (false, none), x => fun k => (x k).2
    | (true, some _), x => x.1
    | (false, some _), x => x.2
  exact restr_of_val (fun j x t => split t ((congrArg A.site t.2.symm).mp x)) fun _ => rfl

end
end ZilberPink.Spectrum.Raw
