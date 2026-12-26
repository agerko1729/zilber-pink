import ZilberPink.Spectrum.Local.Norms
import ZilberPink.Spectrum.Cloud

/-!
# Arrays with synchronized flag words

A row is the hub label. A column splits into a common flag word
and a separate word of ordinary labels on each leaf. We set the
entries to zero whenever the leaf flags disagree.
-/

namespace ZilberPink.Spectrum.Raw
open Thermal Thermal.Matrices
noncomputable section
variable {κ : Type} [Fintype κ] [Nonempty κ] {q d l p : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)

def box (B : MatPower q d l p) : Raw (Option κ) ℂ where
  site := Option.rec (Fin p → Matrices.Index q d) (fun i => Word p l × (Fin p → D i))
  finite := Option.rec (inferInstanceAs (Fintype (Fin p → Matrices.Index q d)))
    (fun i => inferInstanceAs (Fintype (Word p l × (Fin p → D i))))
  val x :=
    let w := (x (some (Classical.arbitrary κ))).1
    if ∀ i, (x (some i)).1 = w then
      B (x none) (fun k => (w k, e (fun i => (x (some i)).2 k)))
    else 0

variable (B : MatPower q d l p)

theorem box_eval (x : (box D e B).Index) (w : Word p l) (h : ∀ i, (x (some i)).1 = w) :
    (box D e B).val x = B (x none) (fun k => (w k, e (fun i => (x (some i)).2 k))) := by
  simp [box, h]

theorem box_off (x : (box D e B).Index) (h : ¬ ∃ w, ∀ i, (x (some i)).1 = w) :
    (box D e B).val x = 0 := if_neg fun hh => h ⟨_, hh⟩

/-- Synchronized labels recovering each prescribed matrix entry. -/
def boxIndex (a : Fin p → Matrices.Index q d) (b : Fin p → Matrices.Index l d) :
    (box D e B).Index :=
  Option.rec a (fun i => (fun k => (b k).1, fun k => e.symm (b k).2 i))

theorem box_entry (a : Fin p → Matrices.Index q d) (b : Fin p → Matrices.Index l d) :
    (box D e B).val (boxIndex D e B a b) = B a b := by
  rw [box_eval D e B _ (fun k => (b k).1) (fun _ => rfl)]
  apply congrArg (B a)
  funext k
  change ((b k).1, e (e.symm (b k).2)) = b k
  rw [e.apply_symm_apply]

theorem box_nonzero_iff : (∃ x, (box D e B).val x ≠ 0) ↔ B ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    simp [box] at hx
  intro h
  by_contra! hz
  apply h
  ext a b
  exact (box_entry D e B a b).symm.trans (hz _)

/-- The labels are independent of the entries. On this common format
the assignment of tensor entries to a matrix is linear. -/
def boxLinear : MatPower q d l p →ₗ[ℂ] ((box D e (0 : MatPower q d l p)).Index → ℂ) where
  toFun C := (box D e C).val
  map_add' C R := by
    funext x
    change (box D e (C + R)).val x = (box D e C).val x + (box D e R).val x
    by_cases h : ∃ w, ∀ i, (x (some i)).1 = w
    · obtain ⟨w, hw⟩ := h
      rw [box_eval D e (C + R) x w hw, box_eval D e C x w hw, box_eval D e R x w hw]
      rfl
    rw [box_off D e (C + R) x h, box_off D e C x h, box_off D e R x h, zero_add]
  map_smul' t C := by
    funext x
    change (box D e (t • C)).val x = t * (box D e C).val x
    by_cases h : ∃ w, ∀ i, (x (some i)).1 = w
    · obtain ⟨w, hw⟩ := h
      rw [box_eval D e (t • C) x w hw, box_eval D e C x w hw]
      rfl
    rw [box_off D e (t • C) x h, box_off D e C x h, mul_zero]

theorem boxLinear_injective :
    Function.Injective (boxLinear (q := q) (l := l) (p := p) D e) := by
  intro C R h
  ext a b
  exact (box_entry D e C a b).symm.trans
    ((congrFun h (boxIndex D e C a b)).trans (box_entry D e R a b))

theorem box_add (C : MatPower q d l p) :
    box D e (B + C) = { box D e B with val := boxLinear D e B + boxLinear D e C } :=
  congrArg (fun u : (box D e B).Index → ℂ => { box D e B with val := u })
    ((boxLinear D e).map_add B C)

theorem box_scale (t : ℂ) :
    box D e (t • B) = { box D e B with val := fun x => t * (box D e B).val x } :=
  congrArg (fun u : (box D e B).Index → ℂ => { box D e B with val := u })
    ((boxLinear D e).map_smul t B)

theorem box_sum {α : Type*} (s : Finset α) (C : α → MatPower q d l p) :
    box D e (∑ i ∈ s, C i) =
      { box D e (0 : MatPower q d l p) with val := ∑ i ∈ s, boxLinear D e (C i) } :=
  congrArg (fun u : (box D e (0 : MatPower q d l p)).Index → ℂ =>
    { box D e (0 : MatPower q d l p) with val := u }) (map_sum (boxLinear D e) C s)

/-- Selecting a sector by its counts can be done at any one leaf. -/
theorem box_projection (c : Counts p l) (i : κ) :
    box D e (projection c B) =
      Local.mask (box D e B) (some i) (fun a => decide (count a.1 = c)) := by
  refine congrArg (fun u : (box D e B).Index → ℂ => { box D e B with val := u })
    (show (box D e (projection c B)).val = _ from funext fun x => ?_)
  change (box D e (projection c B)).val x =
    if decide (count (x (some i)).1 = c) then (box D e B).val x else 0
  by_cases h : ∃ w, ∀ j, (x (some j)).1 = w
  · obtain ⟨w, hw⟩ := h
    simp only [box_eval D e (projection c B) x w hw, box_eval D e B x w hw, hw i, projection, decide_eq_true_eq]
  simp only [box_off D e (projection c B) x h, box_off D e B x h, ite_self]

variable {K : Type*} [Field K]
  (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (σ : K →+* ℂ) (c : Counts p l)

theorem box_sector_val (x : (cloud D e T c).Index) :
    (box D e (sector (T.map σ) c)).val x = σ ((cloud D e T c).val x) := by
  by_cases h : ∃ w, ∀ i, (x (some i)).1 = w
  · obtain ⟨w, hw⟩ := h
    exact (box_eval D e (sector (T.map σ) c) x w hw).trans (cloud_eval D e T c σ x w hw).symm
  rw [box_off D e (sector (T.map σ) c) x h, cloud_off D e T c x h, map_zero]

/-- The embedded cloud is exactly the array of the complex sector. -/
theorem box_sector : box D e (sector (T.map σ) c) =
    ⟨(cloud D e T c).site, fun x => σ ((cloud D e T c).val x)⟩ :=
  congrArg (fun u : (cloud D e T c).Index → ℂ => (⟨(cloud D e T c).site, u⟩ : Raw (Option κ) ℂ))
    (funext (box_sector_val D e T σ c))

private def splitSingles (α : Type) (p : ℕ) :
    (Fin p → α) ≃ (Fin p → Fin 1 → α) where
  toFun x k _ := x k
  invFun y k := y k 0
  left_inv _ := rfl
  right_inv y := funext fun k => funext fun t => congrArg (y k) (Subsingleton.elim 0 t)

private def splitPairs (α β : Type) (p : ℕ) :
    ((Fin p → α) × (Fin p → β)) ≃ (Fin p → (Fin 1 → α) × (Fin 1 → β)) where
  toFun z k := (fun _ => z.1 k, fun _ => z.2 k)
  invFun y := (fun k => (y k).1 0, fun k => (y k).2 0)
  left_inv _ := rfl
  right_inv y := funext fun k => Prod.ext
    (funext fun t => congrArg (y k).1 (Subsingleton.elim 0 t))
    (funext fun t => congrArg (y k).2 (Subsingleton.elim 0 t))

/-- Split every word into p one-letter words. This includes p = 0. -/
theorem box_power (A : Mat q d l) (p : ℕ) :
    (box D e (Thermal.power A p)).Relabel ((box D e (Thermal.power A 1)).power p) := by
  let R := box D e (Thermal.power A p)
  let S := box D e (Thermal.power A 1)
  let E : ∀ i, R.site i ≃ (S.power p).site i :=
    Option.rec (splitSingles _ p) (fun i => splitPairs (Fin l) (D i) p)
  refine ⟨E, fun x => ?_⟩
  let y (k : Fin p) : S.Index := fun i => E i (x i) k
  change R.val x = ∏ k, S.val (y k)
  let o := Classical.arbitrary κ
  let w (i : κ) : Word p l := (x (some i)).1
  by_cases h : ∀ i, w i = w o
  · rw [show R.val x = _ from box_eval D e _ x (w o) h]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk (i : κ) : (y k (some i)).1 = fun _ => w o k :=
      funext fun _ => congrFun (h i) k
    rw [show S.val (y k) = _ from box_eval D e _ _ _ hk, Thermal.power, Fin.prod_univ_one]
    rfl
  have hR : R.val x = 0 := if_neg h
  rw [hR]
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hi
  have hS : S.val (y k) = 0 := by
    apply box_off
    rintro ⟨v, hv⟩
    exact hk (congrFun ((hv i).trans (hv o).symm) 0)
  exact (Finset.prod_eq_zero (Finset.mem_univ k) hS).symm

end
end ZilberPink.Spectrum.Raw

/-!
## Frobenius norm with synchronized flags

The synchronized entries are in bijection with the entries of
the matrix. Extra entries vanish.
-/

namespace ZilberPink.Spectrum.Raw
open Thermal Thermal.Matrices
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {q d l p : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
  (B : MatPower q d l p)

theorem box_norm : (LocalNorm.archimedean (RingHom.id ℂ)).norm (box D e B) = Thermal.frobenius B := by
  classical
  let T := box D e B
  let Y := (Fin p → Matrices.Index q d) × (Fin p → Matrices.Index l d)
  let f : Y → T.Index := fun v => boxIndex D e B v.1 v.2
  let j := Classical.arbitrary κ
  let g : T.Index → Y := fun x => (x none, fun k =>
    ((x (some j)).1 k, e (fun i => (x (some i)).2 k)))
  have hg : Function.LeftInverse g f := by
    rintro ⟨u,v⟩
    refine Prod.ext rfl (funext fun k => ?_)
    change ((v k).1, e (e.symm (v k).2)) = v k
    rw [Equiv.apply_symm_apply]
  let i : Y ↪ T.Index := ⟨f, hg.injective⟩
  have hi (x : T.Index) (hx : x ∉ Finset.univ.map i) : T.val x = 0 := by
    apply box_off
    rintro ⟨w, hw⟩
    apply hx
    refine Finset.mem_map.mpr ⟨g x, Finset.mem_univ _, funext fun k => ?_⟩
    cases k with
    | none => rfl
    | some z =>
      refine Prod.ext ((hw j).trans (hw z).symm) (funext fun t => ?_)
      exact congrFun (e.symm_apply_apply (fun b => (x (some b)).2 t)) z
  rw [LocalNorm.archimedean_norm, Thermal.frobenius]
  congr 1
  change (∑ x : T.Index, ‖T.val x‖^2) = _
  have h : (∑ x ∈ Finset.univ.map i, ‖T.val x‖^2) = ∑ x : T.Index, ‖T.val x‖^2 :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hi _ hx]; simp
  rw [← h, Finset.sum_map, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (fun t : ℂ => ‖t‖^2) (box_entry D e B a b)

end
end ZilberPink.Spectrum.Raw
