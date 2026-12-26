import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic

/-!
# Incoming bits of a parity network

In §A8 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, each copy of a shared bit sends one port of each
kind to the checks. Missing ports carry external bits. A pivot
kind leaves one unknown per check. Counting these unknowns and
sweeping the checks by decreasing rank gives a unique solution
for every right-hand side and every assignment of incoming bits.
-/

namespace ZilberPink.Spectrum.Parity
open Function
noncomputable section
variable {C O S : Type} (e : S → O → C)

abbrev External := {p : C × S // p.1 ∉ Set.range (e p.2)}
abbrev State := (O → ZMod 2) × (External e → ZMod 2)

open Classical in
private def index (c : C) (j : S) : O ⊕ External e :=
  if h : c ∈ Set.range (e j) then .inl h.choose else .inr ⟨(c,j),h⟩

private theorem index_internal (he : ∀ j, Injective (e j)) (j : S) (o : O) :
    index e (e j o) j = .inl o := by
  have h := Set.mem_range_self o (f:=e j)
  rw [index, dif_pos h, he j h.choose_spec]

private theorem index_external (p : External e) : index e p.val.1 p.val.2 = .inr p := by
  rw [index, dif_neg p.property]

def port (p : State e) (c : C) (j : S) := Sum.elim p.1 p.2 (index e c j)

theorem port_internal (he : ∀ j, Injective (e j)) (p : State e) (j : S) (o : O) :
    port e p (e j o) j = p.1 o := by rw [port, index_internal e he]; rfl

theorem port_external (p : State e) (u : External e) :
    port e p u.val.1 u.val.2 = p.2 u := by rw [port, index_external]; rfl

def rhs [Fintype S] (p : State e) (c : C) := ∑ j, port e p c j

theorem port_add (p q : State e) (c : C) (j : S) :
    port e (p+q) c j = port e p c j + port e q c j := by
  unfold port
  cases index e c j <;> rfl

theorem rhs_add [Fintype S] (p q : State e) : rhs e (p+q) = rhs e p + rhs e q := by
  funext c
  simp only [Pi.add_apply, rhs, port_add, Finset.sum_add_distrib]

abbrev Solution [Fintype S] (r : C → ZMod 2) := {p : State e // rhs e p = r}

variable [Fintype C] [Fintype O] [Fintype S] [DecidableEq C] [DecidableEq S]

def incoming (i : S) : Finset (External e) := Finset.univ.filter (fun u => u.val.2 ≠ i)

@[simp] theorem mem_incoming (i : S) (u : External e) : u ∈ incoming e i ↔ u.val.2 ≠ i := by
  simp [incoming]

/-- A check corresponds to its pivot bit. All remaining external
bits are inputs. -/
private def pivot (he : ∀ j, Injective (e j)) (i : S) :
    C ⊕ ↥(incoming e i) ≃ O ⊕ External e where
  toFun := Sum.elim (fun c => index e c i) (fun u => .inr u.val)
  invFun := Sum.elim (fun o => .inl (e i o))
    (fun u => if h : u ∈ incoming e i then .inr ⟨u,h⟩ else .inl u.val.1)
  left_inv := by
    rintro (c | u)
    · by_cases h : c ∈ Set.range (e i)
      · obtain ⟨o,rfl⟩ := h
        simp [index_internal e he]
      · simp only [Sum.elim_inl, index, dif_neg h, Sum.elim_inr]
        simp
    · simp only [Sum.elim_inr, dif_pos u.property]
  right_inv := by
    rintro (o | u)
    · simp [index_internal e he]
    by_cases h : u ∈ incoming e i
    · simp only [Sum.elim_inr, dif_pos h]
    have hi : u.val.2 = i := by simpa using h
    simp only [Sum.elim_inr, dif_neg h, Sum.elim_inl]
    rw [← hi, index_external]

variable (he : ∀ j, Injective (e j)) (i : S)
include he

theorem card_incoming :
    Fintype.card C + (incoming e i).card = Fintype.card O + Fintype.card (External e) := by
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr (pivot e he i)

theorem sum_incoming {G : Type*} [AddCommMonoid G] (y : C → G) :
    (∑ c, y c) + ∑ u ∈ incoming e i, y u.val.1 =
      (∑ o, y (e i o)) + ∑ u : External e, y u.val.1 := by
  let f : O ⊕ External e → G := Sum.elim (fun o => y (e i o)) (fun u => y u.val.1)
  have hp (c : C) : f (index e c i) = y c := by
    by_cases h : c ∈ Set.range (e i)
    · obtain ⟨o,rfl⟩ := h
      rw [index_internal e he]; rfl
    · rw [index,dif_neg h]; rfl
  have h := (pivot e he i).sum_comp f
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  change (∑ c, f (index e c i)) + (∑ u : incoming e i, y u.val.val.1) = _ at h
  simp only [hp, Finset.sum_coe_sort (incoming e i) (fun u => y u.val.1)] at h
  exact h

omit [DecidableEq S] in
theorem card_external :
    Fintype.card C * Fintype.card S = Fintype.card O * Fintype.card S + Fintype.card (External e) := by
  let I := fun u : C × S => u.1 ∈ Set.range (e u.2)
  let f : O × S → Subtype I := fun t => ⟨(e t.2 t.1,t.2),t.1,rfl⟩
  have hf : Bijective f := by
    constructor
    · rintro ⟨o,j⟩ ⟨p,k⟩ h
      obtain ⟨h',rfl⟩ := Prod.mk.inj (congrArg Subtype.val h)
      exact congrArg (·,j) (he j h')
    · rintro ⟨⟨c,j⟩,o,h⟩
      exact ⟨(o,j),Subtype.ext (congrArg (·,j) h)⟩
  let g := (Equiv.sumCongr (Equiv.ofBijective f hf) (Equiv.refl (External e))).trans (Equiv.sumCompl I)
  simpa only [Fintype.card_sum,Fintype.card_prod] using (Fintype.card_congr g).symm

private def record (p : State e) : (C → ZMod 2) × (↥(incoming e i) → ZMod 2) :=
  (rhs e p, fun u => p.2 u.val)

variable (rank : C → ℕ) (hdec : ∀ o j, j ≠ i → rank (e j o) < rank (e i o))
include hdec

private theorem record_injective : Injective (record e i) := by
  intro p q heq
  have hr : rhs e p = rhs e q := congrArg Prod.fst heq
  have hext (u : External e) (hu : u.val.2 ≠ i) : p.2 u = q.2 u :=
    congrFun (congrArg Prod.snd heq) ⟨u,(mem_incoming e i u).mpr hu⟩
  obtain ⟨N,hN⟩ := Finite.exists_le rank
  have hs (n : ℕ) : ∀ c, N-rank c = n → port e p c i = port e q c i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc
      have ho (j : S) (hj : j ≠ i) : port e p c j = port e q c j := by
        by_cases h : c ∈ Set.range (e j)
        · obtain ⟨o,rfl⟩ := h
          have ht : N - rank (e i o) < n := by
            have := hdec o j hj
            have := hN (e i o)
            omega
          simpa only [port_internal e he] using ih _ ht (e i o) rfl
        · let u : External e := ⟨(c,j),h⟩
          exact (port_external e p u).trans ((hext u hj).trans (port_external e q u).symm)
      have ht := congrFun hr c
      rw [rhs, rhs, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at ht
      have hh := Finset.sum_congr rfl (s₁:=Finset.univ.erase i) (fun j hj => ho j (Finset.ne_of_mem_erase hj))
      rw [hh] at ht
      exact add_left_cancel ht
  refine Prod.ext (funext fun o => ?_) (funext fun u => ?_)
  · simpa only [port_internal e he] using hs _ (e i o) rfl
  · by_cases hu : u.val.2 = i
    · have hh := hs _ u.val.1 rfl
      simpa only [←hu, port_external] using hh
    · exact hext u hu

private theorem record_bijective : Bijective (record e i) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨record_injective e he i rank hdec, ?_⟩
  simp only [State, Fintype.card_prod, Fintype.card_fun, ← pow_add, Fintype.card_coe,
    card_incoming e he i]

/-- Each external input word occurs once, even for an inhomogeneous
system of parity equations. -/
theorem projection_bijective (r : C → ZMod 2) :
    Bijective (fun p : Solution e r => fun u : incoming e i => p.val.2 u.val) := by
  obtain ⟨hin,hout⟩ := record_bijective e he i rank hdec
  constructor
  · intro x y h
    exact Subtype.ext (hin (Prod.ext (x.property.trans y.property.symm) h))
  · intro v
    obtain ⟨p,h⟩ := hout (r,v)
    exact ⟨⟨p,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩

theorem external_injective (r : C → ZMod 2) :
    Injective (fun p : Solution e r => p.val.2) := by
  intro x y h
  exact (projection_bijective e he i rank hdec r).1 (funext fun u => congrFun h u.val)

theorem card_solution [DecidableEq O] (r : C → ZMod 2) :
    Fintype.card (Solution e r) = 2^(incoming e i).card := by
  let f := Equiv.ofBijective _ (projection_bijective e he i rank hdec r)
  rw [Fintype.card_congr f, Fintype.card_fun, ZMod.card, Fintype.card_coe]

end
end ZilberPink.Spectrum.Parity

/-!
## The lattice box for parity checks

As in OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A8, a port advances one coordinate of an abstract lattice. We keep
the whole larger box of checks. Its size relative to the box of
origins tends to one. The sweep uses a lattice coordinate as rank,
so it works even if projected positions coincide.
-/

namespace ZilberPink.Spectrum.Parity
open Filter
noncomputable section

abbrev Origin (J : Type) (n : ℕ) := J → Fin (n+1)
abbrev Check (J : Type) (n : ℕ) := J → Fin (n+2)

variable {J : Type} [DecidableEq J] {n : ℕ}

def edge (j : J) (o : Origin J n) : Check J n :=
  fun i => ⟨(o i).val + if i = j then 1 else 0, by have := (o i).isLt; split <;> omega⟩

theorem edge_injective (j : J) : Function.Injective (edge (n := n) j) := by
  intro o p h
  funext i
  exact Fin.ext (Nat.add_right_cancel (congrArg (fun c : Check J n => (c i).val) h))

def rank (j : J) (c : Check J n) := (c j).val

theorem edge_decreases (j : J) (o : Origin J n) (i : J) (hi : i ≠ j) :
    rank j (edge i o) < rank j (edge j o) := by
  simp [rank, edge, Ne.symm hi]

variable [Fintype J]

def position (y : J → ℂ) (o : Origin J n) := ∑ i, ((o i).val : ℂ) * y i

def position' (y : J → ℂ) (c : Check J n) := position (n := n+1) y c

theorem position_edge (y : J → ℂ) (j : J) (o : Origin J n) :
    position' y (edge j o) = position y o + y j := by
  simp [position', position, edge, add_mul, Finset.sum_add_distrib, ite_mul]

variable (J)

theorem card_origin (n : ℕ) : Fintype.card (Origin J n) = (n+1)^Fintype.card J := by
  simp [Origin]

theorem card_check (n : ℕ) : Fintype.card (Check J n) = (n+2)^Fintype.card J := by
  simp [Check]

theorem card_ratio :
    Tendsto (fun n => (Fintype.card (Check J n):ℝ) / Fintype.card (Origin J n)) atTop (nhds 1) := by
  have h : Tendsto (fun n : ℕ => 1 + 1/((n:ℝ)+1)) atTop (nhds 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have he (n : ℕ) : ((n:ℝ)+2)/(n+1) = 1 + 1/(n+1) := by
    rw [show (n:ℝ)+2 = (n+1)+1 by ring, add_div, div_self (by positivity)]
  simpa only [card_check, card_origin, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    ← div_pow, he, one_pow] using h.pow (Fintype.card J)

theorem card_gap [Nontrivial J] (n : ℕ) :
    2 ≤ Fintype.card (Check J n) - Fintype.card (Origin J n) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J)).ne'
  have hk' : 1 ≤ k := by have := Fintype.one_lt_card (α := J); omega
  have h₂ : 2 ≤ (n+2)^k :=
    (show 2 ≤ (n+2)^1 by simp).trans (Nat.pow_le_pow_right (by omega) hk')
  have h := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (show n+1 ≤ n+2 by omega) k)
  rw [card_check, card_origin, hk, pow_succ, pow_succ, Nat.mul_succ ((n+2)^k) (n+1)]
  omega

/-- This applies even when the label uses just one kind of port. -/
theorem external_nontrivial [Nontrivial J] {S : Type} [Fintype S] [Nonempty S]
    (f : S → J) (n : ℕ) : Nontrivial (External (edge (n := n) ∘ f)) := by
  classical
  have h := card_incoming (edge (n := n) ∘ f) (fun j => edge_injective (f j)) (Classical.arbitrary S)
  have hg := card_gap J n
  apply Fintype.one_lt_card_iff_nontrivial.mp
  omega

end
end ZilberPink.Spectrum.Parity
