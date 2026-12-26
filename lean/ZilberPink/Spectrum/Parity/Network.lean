import ZilberPink.Spectrum.Gathering.InformationSets
import ZilberPink.Spectrum.Parity.Transfer

/-!
# A lower bound for a network of shared bits

Every pivot gives an information set. The position sums of these
sets differ only by the number of origins times the pivot position.
This gives the lower bound in §A8 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, without the Gaussian cut formula.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
variable {C O S : Type} [Fintype C] [Fintype O] [Fintype S]
  [DecidableEq C] [DecidableEq O] [DecidableEq S] [Nonempty S]
  (e : S → O → C) (he : ∀ j, Function.Injective (e j))
  (rank : S → C → ℕ) (hdec : ∀ i o j, j ≠ i → rank i (e j o) < rank i (e i o))

def row (r : C → ZMod 2) (p : Solution e r) (u : External e) : Fin 2 := p.val.2 u

variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
  (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (hm : F.IsMinimal)

include he hdec hw hd hm in
theorem code_lower [Nontrivial (External e)] (r : C → ZMod 2)
    (x : S → ℂ) (z : O → ℂ) (y : C → ℂ) (hpos : ∀ j o, y (e j o) = z o + x j) :
    Fintype.card O * W (Config.of (fun u : Bool × S => x u.2)) ≤
      Code.price F (fun u : External e => y u.val.1) (row e r) := by
  let a := Classical.arbitrary S
  let I : Bool × S → Finset (External e) := fun u => incoming e u.2
  let d := (incoming e a).card
  have hi (u) : (I u).card = d := Nat.add_left_cancel
    ((card_incoming e he u.2).trans (card_incoming e he a).symm)
  have hr : Code.Decodes (row e r) I := fun u p q hp =>
    (projection_bijective e he u.2 (rank u.2) (hdec u.2) r).1 (funext fun v => hp _ v.property)
  have h := Code.information_width F hw hd hm (row e r) I d
    (card_solution e he a (rank a) (hdec a) r) hi hr (fun u => y u.val.1)
  let c := (∑ o, z o) + (∑ u : External e, y u.val.1) - ∑ b, y b
  let V := Config.of (fun u : Bool × S => x u.2)
  have hv (u : Bool × S) :
      ∑ v ∈ I u, y v.val.1 = (Fintype.card O : ℝ) • x u.2 + c := by
    have ha := sum_incoming e he u.2 y
    simp only [hpos, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at ha
    unfold I c
    rw [Nat.cast_smul_eq_nsmul ℝ]
    linear_combination ha
  simp_rw [hv] at h
  change W ((V.move ((Fintype.card O:ℝ) • ·)).move (· + c)) ≤ _ at h
  rwa [F.width_translate hw hd, F.width_scale hw hd hm _ (Nat.cast_nonneg _)] at h

end
end ZilberPink.Spectrum.Parity

/-! Place the internal and external ports at the checks. -/

namespace ZilberPink.Spectrum.Parity
open private index from ZilberPink.Spectrum.Parity.Sweep
noncomputable section
variable {C O S : Type} [Fintype C] [Fintype O] [Fintype S]
  [DecidableEq C] [DecidableEq O] [DecidableEq S] (e : S → O → C)
  (K : Type*) [Field K]

def internal (v : O × S) := e v.2 v.1
def external (u : External e) := u.val.1

open Classical in
/-- Fill missing ports with external bits at the same check. -/
def test : Test (internal e) (external e) := fun c x y =>
  ∑ j, if h : c ∈ Set.range (e j)
    then x ⟨(h.choose,j),h.choose_spec⟩ else y ⟨⟨(c,j),h⟩,rfl⟩

omit [DecidableEq O] [DecidableEq S] [Fintype C] in
theorem query_repeat (w : bits O) (y : bits (External e)) :
    query (test e) (repeatPort w, y) = rhs e (w,y) := by
  classical
  funext c
  unfold query test rhs
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold port index
  split_ifs <;> rfl

theorem test_restores (he : ∀ j, Function.Injective (e j)) (i : S) (rank : C → ℕ)
    (hdec : ∀ o j, j ≠ i → rank (e j o) < rank (e i o)) :
    Restores (test e) (sharedInput K) (checksOutput e K) :=
  restore_response e K _ (query_repeat e) he i rank hdec

def output : Raw C K := wire (external e) (checksOutput e K)

theorem output_eq : output e K = Raw.merge (external e) (Code.array K (row e 0)) := rfl

variable (he : ∀ j, Function.Injective (e j))
    (rank : S → C → ℕ) (hdec : ∀ i o j, j ≠ i → rank i (e j o) < rank i (e i o))
    [Nonempty S]
include he hdec

theorem output_nonzero [Nonempty C] : Tensor.ofRaw (output e K) ≠ 0 := by
  classical
  let a := Classical.arbitrary S
  obtain ⟨p,_⟩ := (projection_bijective e he a (rank a) (hdec a) 0).2 0
  refine (Tensor.nonzero_iff _).mpr ⟨pull (external e) p.val.2, ?_⟩
  change checksOutput e K p.val.2 ≠ 0
  have hi := external_injective e he a (rank a) (hdec a) 0
  letI := Classical.decEq (bits (External e))
  change (∑ q : Solution e 0, if q.val.2 = p.val.2 then (1:K) else 0) ≠ 0
  simp [hi.eq_iff]

variable {K} [NumberField K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (hm : F.IsMinimal)

include hw hd hm in
theorem output_price [Nontrivial C] [Nontrivial (External e)]
    (x : S → ℂ) (z : O → ℂ) (y : C → ℂ) (hpos : ∀ j o, y (e j o) = z o + x j) :
    Fintype.card O * W (Config.of (fun u : Bool × S => x u.2)) * Real.log 2 ≤
      F.prices (Config.of y) (Tensor.ofRaw (output e K)) := by
  have h := code_lower e he rank hdec F hw hd hm 0 x z y hpos
  have hu := (le_div_iff₀ (Real.log_pos one_lt_two)).mp h
  rw [output_eq]
  exact hu.trans_eq (F.compatible (Config.of (y ∘ external e)) (Config.of y) (external e) rfl (Tensor.ofRaw (Code.array K (row e 0))))

end
end ZilberPink.Spectrum.Parity
