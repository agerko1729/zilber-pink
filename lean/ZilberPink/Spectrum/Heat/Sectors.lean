import ZilberPink.Spectrum.Cloud
import ZilberPink.Spectrum.Gathering.Records
import ZilberPink.Spectrum.Parity.Grid
import ZilberPink.Spectrum.Presentations.Equations

/-!
# A switch between two arrangements of the same register

A word records the copies using the second branch. Each cloud
leg knows the word. The hub receives only the register values.
-/

namespace ZilberPink.Spectrum.Heat
noncomputable section

abbrev Word (p k : ℕ) := {s : Finset (Fin p) // s.card = k}

theorem word_card (p k : ℕ) : Fintype.card (Word p k) = p.choose k := by
  simp [Word,Fintype.card_finset_len]

def places {p k : ℕ} (w : Word p k) (b : Bool) := if b then w.val else w.valᶜ

abbrev Side (D : Type) (p k : ℕ) (b : Bool) := Σ w : Word p k, (↥(places w b) → D)

def port {κ : Type} (o j : κ) : Option Bool → Option κ
  | none => none
  | some false => some o
  | some true => some j

section Single
variable (K : Type*) [Field K] (D : Type) [Fintype D] (p k : ℕ)

abbrev letter : Option Bool → Type := Option.rec (Fin p → D) (Side D p k)

instance : ∀ i, Fintype (letter D p k i) :=
  Option.rec (inferInstanceAs (Fintype (Fin p → D))) (fun b => inferInstanceAs (Fintype (Side D p k b)))

def send (m : Word p k × (Fin p → D)) : ∀ i, letter D p k i :=
  Option.rec m.2 (fun _ => ⟨m.1,fun r => m.2 r⟩)

def single : Raw (Option Bool) K := Code.array K (send D p k)

omit [Fintype D] in
theorem send_injective : Function.Injective (send D p k) := fun _ _ he =>
  Prod.ext (congrArg Sigma.fst (congrFun he (some false))) (congrFun he none)

theorem single_ne [Nonempty D] (h : k ≤ p) : (single K D p k).val ≠ 0 := by
  classical
  haveI : Nonempty (Word p k) := Fintype.card_pos_iff.mp (by rw [word_card]; exact Nat.choose_pos h)
  let m := Classical.arbitrary (Word p k × (Fin p → D))
  intro he
  have hx := congrFun he (send D p k m)
  simp [single,Code.array,(send_injective D p k).eq_iff] at hx
  exact one_ne_zero hx

end Single

variable (K : Type*) [Field K] {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V]
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (u : (∀ j, D j) ≃ V) (v : (∀ j, E j) ≃ V)

def switch (a b : ℂ) : Raw (Option κ) ℂ :=
  Raw.rows (fun j => D j ⊕ E j) (Raw.tagRows D E
    (a • (1 : Matrix V V ℂ).submatrix id u) (b • (1 : Matrix V V ℂ).submatrix id v))

abbrev format (p : ℕ) (i : Option κ) := Fin p → Option.rec (motive:=fun _ => Type) V (fun j => D j ⊕ E j) i

instance (p : ℕ) (i : Option κ) : Fintype (format (V:=V) D E p i) :=
  ((Raw.rows (fun j => D j ⊕ E j) (0 : Matrix V _ ℂ)).power p).finite i

def record (p k : ℕ) (m : Word p k × (Fin p → V)) : ∀ i, format (V:=V) D E p i :=
  Option.rec m.2 (fun j r =>
    if r ∈ m.1.val then .inr (v.symm (m.2 r) j) else .inl (u.symm (m.2 r) j))

def sector (p k : ℕ) : Raw (Option κ) K :=
  Code.array K (record D E u v p k)

end
end ZilberPink.Spectrum.Heat

/-!
## Splitting powers of a switch by branch count

Each sector has one distinct basis entry per word and hub
register. Its squared Frobenius norm counts these entries.
-/

namespace ZilberPink.Spectrum.Heat
open Matrix
noncomputable section
variable (K : Type*) [Field K] {κ V : Type} [Fintype V]
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (u : (∀ j, D j) ≃ V) (v : (∀ j, E j) ≃ V)

theorem sector_map (p k : ℕ) (σ : K →+* ℂ) :
    (sector K D E u v p k).mapField σ = sector ℂ D E u v p k := by
  unfold Raw.mapField sector Code.array
  congr 1
  funext x
  simp only [map_sum,apply_ite,map_one,map_zero]

variable [Nonempty κ]

omit [Fintype V] [∀ j, Fintype (D j)] [∀ j, Fintype (E j)] in
private theorem word_unique {p k l : ℕ} {m : Word p k × (Fin p → V)} {n : Word p l × (Fin p → V)}
    (he : record D E u v p k m = record D E u v p l n) : m.1.val = n.1.val := by
  ext r
  have h := congrFun (congrFun he (some (Classical.arbitrary κ))) r
  by_cases a : r ∈ m.1.val <;> by_cases b : r ∈ n.1.val <;> simp [record,a,b] at h ⊢

omit [Fintype V] [∀ j, Fintype (D j)] [∀ j, Fintype (E j)] in
theorem record_injective (p k : ℕ) : Function.Injective (record D E u v p k) := fun _ _ he =>
  Prod.ext (Subtype.ext (word_unique D E u v he)) (congrFun he none)

private theorem sector_at (p k : ℕ) (m : Word p k × (Fin p → V)) :
    (sector K D E u v p k).val (record D E u v p k m) = 1 := by
  classical
  simp [sector,Code.array,(record_injective D E u v p k).eq_iff]

theorem sector_ne [Nonempty V] (p k : ℕ) (h : k ≤ p) : (sector K D E u v p k).val ≠ 0 := by
  haveI : Nonempty (Word p k) := Fintype.card_pos_iff.mp (by rw [word_card]; exact Nat.choose_pos h)
  let m := Classical.arbitrary (Word p k × (Fin p → V))
  exact fun he => one_ne_zero ((sector_at K D E u v p k m).symm.trans (congrFun he _))

variable [Fintype κ] [DecidableEq κ]

theorem sector_sq (p k : ℕ) :
    ∑ x, ‖(sector ℂ D E u v p k).val x‖^2 = (p.choose k : ℝ)*(Fintype.card V:ℝ)^p := by
  classical
  have he (x : ∀ i, format (V:=V) D E p i) :
      ‖(sector ℂ D E u v p k).val x‖^2 = ∑ m, if record D E u v p k m = x then (1:ℝ) else 0 := by
    by_cases hx : ∃ m, record D E u v p k m = x
    · obtain ⟨m,rfl⟩ := hx
      simp [sector_at,(record_injective D E u v p k).eq_iff]
    push Not at hx
    simp [sector,Code.array,hx]
  change (∑ x : ∀ i, format (V:=V) D E p i, ‖(sector ℂ D E u v p k).val x‖^2) = _
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

variable [DecidableEq V] (a b : ℂ) (p : ℕ)
local notation "T" => switch D E u v a b

private theorem switch_support (x : (T).Index) (hx : (T).val x ≠ 0) :
    (∀ j, x (some j) = Sum.inl (u.symm (x none) j)) ∨
    (∀ j, x (some j) = Sum.inr (v.symm (x none) j)) := by
  classical
  let c := fun j => x (some j)
  let r := x none
  change Raw.tagRows D E _ _ r c ≠ 0 at hx
  by_cases hl : ∃ y : ∀ j, D j, (fun j => Sum.inl (y j)) = c
  · obtain ⟨y,hy⟩ := hl
    rw [← hy,Raw.tagRows_inl] at hx
    simp [one_apply] at hx
    have hr : r = u y := hx.1
    exact Or.inl fun j => (congrFun hy j).symm.trans (by simp [← show r = x none from rfl,hr])
  by_cases hh : ∃ y : ∀ j, E j, (fun j => Sum.inr (y j)) = c
  · obtain ⟨y,hy⟩ := hh
    rw [← hy,Raw.tagRows_inr] at hx
    simp [one_apply] at hx
    have hr : r = v y := hx.1
    exact Or.inr fun j => (congrFun hy j).symm.trans (by simp [← show r = x none from rfl,hr])
  push Not at hl hh
  exact (hx (Raw.tagRows_off D E _ _ _ _ hl hh)).elim

private theorem power_support (x : ((T).power p).Index) (hx : ((T).power p).val x ≠ 0) :
    ∃ (k : Fin (p+1)) (m : Word p k × (Fin p → V)), record D E u v p k m = x := by
  classical
  change (∏ r : Fin p, (T).val (fun i => x i r)) ≠ 0 at hx
  have ht r := switch_support D E u v a b (fun i => x i r)
    ((Finset.prod_ne_zero_iff.mp hx) r (Finset.mem_univ r))
  let s := Finset.univ.filter fun r : Fin p => ∀ j, x (some j) r = Sum.inr (v.symm (x none r) j)
  have hs : s.card < p+1 := Nat.lt_succ_of_le (by simpa using s.card_le_univ)
  refine ⟨⟨s.card,hs⟩,(⟨s,rfl⟩,x none),?_⟩
  funext i r
  cases i with
  | none => rfl
  | some j =>
    change (if r ∈ s then _ else _) = _
    split
    · rename_i h
      exact ((Finset.mem_filter.mp h).2 j).symm
    · rename_i h
      exact ((ht r).resolve_right (fun H => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)) j).symm

private theorem power_at (k : ℕ) (m : Word p k × (Fin p → V)) :
    ((T).power p).val (record D E u v p k m) = a^(p-k)*b^k := by
  classical
  change (∏ r, (T).val (fun i => record D E u v p k m i r)) = _
  have he r : (T).val (fun i => record D E u v p k m i r) = if r ∈ m.1.val then b else a := by
    by_cases h : r ∈ m.1.val <;> simp [switch,Raw.rows,record,h,one_apply]
  simp_rw [he]
  rw [Finset.prod_ite]
  have he' : Finset.univ.filter (fun r => r ∉ m.1.val) = m.1.valᶜ := by ext; simp
  simp [he',Finset.card_compl,m.1.property,mul_comm]

theorem switch_power (x : ((T).power p).Index) :
    ((T).power p).val x = ∑ k : Fin (p+1), a^(p-k.val)*b^k.val * (sector ℂ D E u v p k).val x := by
  classical
  by_cases h : ∃ (k : Fin (p+1)) (m : Word p k × (Fin p → V)), record D E u v p k m = x
  · obtain ⟨k,m,rfl⟩ := h
    rw [power_at,Finset.sum_eq_single k,sector_at,mul_one]
    · intro l _ hl
      have hh (n : Word p l × (Fin p → V)) : record D E u v p l n ≠ record D E u v p k m := by
        intro he
        apply hl
        exact Fin.ext (n.1.property.symm.trans ((congrArg Finset.card
          (word_unique D E u v he)).trans m.1.property))
      simp [sector,Code.array,hh]
    · simp
  have hz : ((T).power p).val x = 0 := by
    by_contra hx
    exact h (power_support D E u v a b p x hx)
  rw [hz]
  push Not at h
  simp [sector,Code.array,h]

end
end ZilberPink.Spectrum.Heat

/-!
## Synchronizing branch words at one cloud leg

In the product of single-wire sectors the neutral leg sees every
word. It discards tuples with unequal words. Each remaining leg
can reconstruct its part of the joint sector from its own data.
This gives an ordinary restriction with no shared-label cost.
-/

namespace ZilberPink.Spectrum.Heat
open Tensor
noncomputable section
variable (K : Type*) [Field K]

open Classical in
private theorem entry {ι α : Type} [Fintype α] {Z : ι → Type} [∀ i, Fintype (Z i)]
    (m : α → ∀ i, Z i) (hm : Function.Injective m) (x : ∀ i, Z i) :
    (Code.array K m).val x = if ∃ t, m t = x then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    simp [Code.array,hm.eq_iff]
  · rename_i h
    push Not at h
    simp [Code.array,h]

variable {κ V : Type} (D E : κ → Type) (u : (∀ j, D j) ≃ V) (v : (∀ j, E j) ≃ V)
    (p k : ℕ) (o : κ)
local notation "M" => Word p k × (Fin p → V)

private abbrev slot (i : Option κ) :=
  ∀ j (t : {t // port o j t = i}), letter (E j) p k t

private def packed (m : M) : ∀ i, slot E p k o i := fun _ j t =>
  send (E j) p k (m.1,fun r => v.symm (m.2 r) j) t

private def atWire (x : ∀ i, slot E p k o i) (j : κ) : ∀ t, letter (E j) p k t :=
  fun t => x (port o j t) j ⟨t,rfl⟩

private def agrees (x : slot E p k o (some o)) :=
  ∀ j, (x j ⟨some false,rfl⟩).1 = (x o ⟨some false,rfl⟩).1

local notation "P" => packed E v p k o

private theorem packed_injective : Function.Injective P := by
  intro m n h
  have he j := send_injective (E j) p k (congrArg (fun x => atWire E p k o x j) h)
  have hw := congrArg Prod.fst (he o)
  refine Prod.ext hw (funext fun r => v.symm.injective (funext fun j => ?_))
  exact congrFun (congrArg Prod.snd (he j)) r

private theorem synchronized (x : ∀ i, slot E p k o i) :
    (∃ m, P m = x) ↔ agrees E p k o (x (some o)) ∧
      ∀ j, ∃ t, send (E j) p k t = atWire E p k o x j := by
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨fun _ => rfl,fun j => ⟨(m.1,fun r => v.symm (m.2 r) j),rfl⟩⟩
  rintro ⟨h,hj⟩
  choose y hy using hj
  have hw j : (y j).1 = (x (some o) j ⟨some false,rfl⟩).1 :=
    congrArg Sigma.fst (congrFun (hy j) (some false))
  let m : M := ((y o).1,fun r => v (fun j => (y j).2 r))
  have hm j : (m.1,fun r => v.symm (m.2 r) j) = y j := by
    refine Prod.ext ((hw o).trans ((h j).symm.trans (hw j).symm)) ?_
    simp [m]
  refine ⟨m,funext fun i => funext fun j => funext fun t => ?_⟩
  obtain ⟨t,rfl⟩ := t
  exact congrFun ((congrArg (send (E j) p k) (hm j)).trans (hy j)) t

/-- On supported letters the output depends only on the input at that leg. -/
private theorem read (ho : ∀ j, j ≠ o → Subsingleton (D j))
    (m n : M) (i : Option κ) (h : P m i = P n i) :
    record D E u v p k m i = record D E u v p k n i := by
  cases i with
  | none =>
    refine funext fun r => v.symm.injective (funext fun j => ?_)
    exact congrFun (congrFun (congrFun h j) ⟨none,rfl⟩) r
  | some j =>
    obtain ⟨w,x⟩ := m
    obtain ⟨z,y⟩ := n
    have hw : w = z := congrArg Sigma.fst (congrFun (congrFun h j) ⟨some true,rfl⟩)
    subst z
    have he (l : κ) (b : Bool) (hb : port o l (some b) = some j) (r : ↥(places w b)) :
        v.symm (x r) l = v.symm (y r) l := by
      have hh := congrFun (congrFun h l) ⟨some b,hb⟩
      exact congrFun (eq_of_heq (Sigma.mk.inj hh).2) r
    funext r
    by_cases hr : r ∈ w.val
    · simp only [record,if_pos hr]
      exact congrArg Sum.inr (he j true rfl ⟨r,hr⟩)
    simp only [record,if_neg hr]
    by_cases hjo : j = o
    · have hh : x r = y r := v.symm.injective (funext fun l =>
        he l false (by simp [port,hjo]) ⟨r,Finset.mem_compl.mpr hr⟩)
      rw [hh]
    haveI := ho j hjo
    exact congrArg Sum.inl (Subsingleton.elim _ _)

variable [Fintype κ] [DecidableEq κ] [Fintype V] [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

open private Raw.restr_mask from ZilberPink.Spectrum.Cloud in
private theorem projection :
    (Code.array K P).Restr (Parity.stack (fun j => Raw.merge (port o j) (single K (E j) p k))) := by
  classical
  refine Raw.restr_mask (fun _ t => t) (some o) (fun z => if agrees E p k o z then 1 else 0) fun x => ?_
  change (Code.array K P).val x = _ * ∏ j, (Code.array K (send (E j) p k)).val (atWire E p k o x j)
  rw [entry K _ (packed_injective E v p k o)]
  simp_rw [entry K _ (send_injective _ _ _)]
  simp only [synchronized E v p k o,ite_and,ite_mul,one_mul,zero_mul]
  congr 1
  split
  · rename_i h
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [if_pos (h i)]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [if_neg hi]

theorem sector_le [Nonempty V] (ho : ∀ j, j ≠ o → Subsingleton (D j)) :
    ofRaw (sector K D E u v p k) ≤ ∏ j, ofRaw (Raw.merge (port o j) (single K (E j) p k)) := by
  classical
  rw [← Parity.stack_eq]
  refine Raw.Restr.trans ?_ (projection K E v p k o)
  let fallback := record D E u v p 0 (⟨∅,rfl⟩,fun _ => Classical.arbitrary V)
  let f (i : Option κ) (x : slot E p k o i) :=
    if h : ∃ m, P m i = x then record D E u v p k h.choose i else fallback i
  refine Code.transform K P (record D E u v p k) f fun m i => ?_
  have hm : ∃ n, P n i = P m i := ⟨m,rfl⟩
  simp only [f,dif_pos hm]
  exact read D E u v p k o ho _ _ _ hm.choose_spec

end
end ZilberPink.Spectrum.Heat
