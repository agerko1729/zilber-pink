import ZilberPink.Spectrum.Boundary.Discard
import ZilberPink.Spectrum.Parity.Transfer
import ZilberPink.Spectrum.Local.Places

/-!
# A product over a finite set of origins

The output at each site groups a separate register for each
origin. Enumerating the origins preserves both the tensor
class and every local norm.
-/

namespace ZilberPink.Spectrum.Parity
open Tensor
open private Raw.packed Raw.packed_eq from ZilberPink.Spectrum.Boundary.Types
open private LocalNorm.norm_packed from ZilberPink.Spectrum.Boundary.Discard
noncomputable section
variable {ι τ O : Type} {K : Type*} [Field K] [Fintype O] [DecidableEq O]

def stack (A : O → Raw τ K) : Raw τ K :=
  ⟨fun c => ∀ o, (A o).site c, fun x => ∏ o, (A o).val (fun c => x c o)⟩

def grid [Fintype ι] [DecidableEq ι] [DecidableEq τ] (f : O → ι → τ) (X : Raw ι K) : Raw τ K :=
  stack fun o => Raw.merge (f o) X

theorem stack_reindex {P : Type} [Fintype P] [DecidableEq P] (e : P ≃ O) (A : O → Raw τ K) :
    (stack A).Relabel (stack (A ∘ e)) := by
  refine ⟨fun c => (Equiv.piCongrLeft (fun o => (A o).site c) e).symm,fun x => ?_⟩
  exact (e.prod_comp (fun o => (A o).val (fun c => x c o))).symm

variable [Fintype τ] [DecidableEq τ]

theorem stack_eq (A : O → Raw τ K) : ofRaw (stack A) = ∏ o, ofRaw (A o) := by
  let e := (Fintype.equivFin O).symm
  have h : (stack A).Relabel (Raw.packed (A ∘ e)) := stack_reindex e A
  rw [Tensor.eq_iff.mpr h.same, Raw.packed_eq]
  exact e.prod_comp (fun o => ofRaw (A o))

theorem norm_stack (N : LocalNorm τ K) (A : O → Raw τ K) : N.norm (stack A) = ∏ o, N.norm (A o) := by
  let e := (Fintype.equivFin O).symm
  have h : (stack A).Relabel (Raw.packed (A ∘ e)) := stack_reindex e A
  rw [h.elim (N.reindex _ _), LocalNorm.norm_packed]
  exact e.prod_comp (fun o => N.norm (A o))

end
end ZilberPink.Spectrum.Parity

/-!
## Shared inputs on the parity grid

In §A8 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, a grid of products is regrouped by factors. These
changes are bijections on each leg. In particular they preserve
local norms even for an error coupling all the factors.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
variable {O ι C : Type} {K : Type*} [Field K]
    [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (f : O → ι → C)

theorem grid_times (X Y : Raw ι K) :
    (grid f (X.times Y)).Relabel ((grid f X).times (grid f Y)) := by
  let e (c : C) : (grid f (X.times Y)).site c ≃ ((grid f X).times (grid f Y)).site c :=
    { toFun := fun x => (fun o i => (x o i).1, fun o i => (x o i).2)
      invFun := fun x o i => (x.1 o i, x.2 o i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e,fun _ => Finset.prod_mul_distrib⟩

theorem grid_power (X : Raw ι K) (n : ℕ) :
    (grid f (X.power n)).Relabel ((grid f X).power n) := by
  let e (c : C) : (grid f (X.power n)).site c ≃ ((grid f X).power n).site c :=
    { toFun := fun x k o i => x o i k
      invFun := fun x o i k => x k o i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e,fun x => ?_⟩
  let a (o : O) (k : Fin n) := X.val (fun i => x (f o i) o ⟨i,rfl⟩ k)
  change (∏ o, ∏ k, a o k) = ∏ k, ∏ o, a o k
  exact Finset.prod_comm

theorem norm_grid [Fintype C] [NumberField K] [Scaling K] (X : Raw ι K) (v : Places K) :
    (Scaled.placesNorm v).norm (grid f X) = ((Scaled.placesNorm v).norm X)^Fintype.card O := by
  have h (o : O) : (Scaled.placesNorm v).norm (Raw.merge (f o) X) = (Scaled.placesNorm v).norm X := by
    cases v with
    | inl w => exact LocalNorm.archimedean_merge _ _ _
    | inr w => exact LocalNorm.maximum_merge _ _ _
  simp only [grid, norm_stack, h, Finset.prod_const, Finset.card_univ]

variable {S : Type} [Fintype S]

private theorem sharedInput_eq (x : bits (O × S)) :
    sharedInput K x = ∏ o : O, (Raw.diagonal 2 : Raw S K).val (fun j => x (o,j)) := by
  classical
  unfold sharedInput Code.array Raw.diagonal
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : repeatPort w = x ↔ ∀ o, (fun _ : S => w o) = fun j => x (o,j) := by
    simp only [funext_iff, Prod.forall, repeatPort]
  by_cases he : repeatPort w = x
  · rw [if_pos he]
    exact (Finset.prod_eq_one (fun i _ => if_pos (h.mp he i))).symm
  rw [if_neg he]
  obtain ⟨i,hi⟩ := not_forall.mp (mt h.mpr he)
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- A separate shared bit at every origin supplies exactly the
corresponding parity ports, even when several share a check. -/
theorem grid_ports [DecidableEq S] (g : S → ι) :
    (grid f (Raw.merge g (Raw.diagonal 2 : Raw S K))).Relabel
      (wire (fun v : O × S => f v.1 (g v.2)) (sharedInput K)) := by
  let X := grid f (Raw.merge g (Raw.diagonal 2 : Raw S K))
  let Y := wire (fun v : O × S => f v.1 (g v.2)) (sharedInput K)
  let e (c : C) : X.site c ≃ Y.site c :=
    { toFun := fun x v => x v.val.1 ⟨g v.val.2,v.property⟩ ⟨v.val.2,rfl⟩
      invFun := fun x o i j => x ⟨(o,j.val), (congrArg (f o) j.property).trans i.property⟩
      left_inv := by
        intro x
        funext o i j
        obtain ⟨i,hi⟩ := i
        obtain ⟨j,hj⟩ := j
        change g j = i at hj
        subst i
        rfl
      right_inv := fun _ => rfl }
  refine ⟨e,fun x => ?_⟩
  exact (sharedInput_eq (K := K)
    (fun v : O × S => x (f v.1 (g v.2)) v.1 ⟨g v.2,rfl⟩ ⟨v.2,rfl⟩)).symm

theorem grid_shared (S : Finset ι) :
    (grid f (Raw.merge (Subtype.val : ↥S → ι) (Raw.diagonal 2 : Raw ↥S K))).Relabel
      (wire (fun v : O × ↥S => f v.1 v.2) (sharedInput K)) :=
  grid_ports f Subtype.val

end
end ZilberPink.Spectrum.Parity

/-!
## The price of the remainder on a translated grid

For the shared-label argument of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*, §A8, use a decomposition into an
error and a remainder. Replace one tile at a time by its error.
Every difference contains a remainder with the original price gap.
The cost of adding these differences depends only on the positions
and the number of tiles.
-/

namespace ZilberPink.Spectrum.Parity
open Tensor
noncomputable section
variable {ι τ O : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] [Fintype O] [DecidableEq O]

open private Raw.scale_restr from ZilberPink.Spectrum.DirectSum in
private theorem replace_le [Nonempty ι] (A : Raw ι K) (E : A.Index → K) :
    ofRaw (A.replace E) ≤ ofRaw A + ofRaw (A.rest E) := by
  have hz : ofRaw (A.replace (E-A.val)) ≤ ofRaw (A.rest E) := by
    apply Tensor.restricts.mpr
    exact Raw.scale_restr A _ _ (-1) (fun _ => by simp)
  refine le_trans ?_ (Tensor.bounded.add₂ (le_refl _) hz)
  apply Tensor.restricts.mpr
  refine Raw.restr_of_sum (fun _ => id) (fun _ => id) fun x => ?_
  change E x = A.val x + (E x - A.val x)
  abel

variable (f : O → ι → τ) (A : Raw ι K)

private def values (u : O → A.Index → K) (w : (grid f A).Index) : K :=
  ∏ o, u o (fun i => w (f o i) o ⟨i,rfl⟩)

private theorem values_eq (u : O → A.Index → K) :
    ofRaw ((grid f A).replace (values f A u)) = ∏ o, place (f o) (ofRaw (A.replace (u o))) :=
  stack_eq (fun o => Raw.merge (f o) (A.replace (u o)))

omit [Fintype τ] in
private theorem values_sub (u : O → A.Index → K) (j : O) (v : A.Index → K) :
    values f A u - values f A (Function.update u j v) =
      values f A (Function.update u j (u j - v)) := by
  funext w
  let x (o : O) : A.Index := fun i => w (f o i) o ⟨i,rfl⟩
  let p := ∏ o ∈ Finset.univ.erase j, u o (x o)
  have he (v' : A.Index → K) : values f A (Function.update u j v') w = v' (x j)*p := by
    change (∏ o, Function.update u j v' o (x o)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg (v' (x j) * ·) (Finset.prod_congr rfl fun o ho => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ho)])
  have h := he (u j)
  rw [Function.update_eq_self] at h
  rw [Pi.sub_apply,h,he,he,Pi.sub_apply,sub_mul]

variable [Nontrivial ι] [Nontrivial τ] [NumberField K] {W : Config ℂ → ℝ}
  (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)

include hw in
private theorem add_price (C : Config ℂ) {U V Z : Tensor C.leg K} {b : ℝ}
    (h : Z ≤ U+V) (hu : U ≠ 0 → F.prices C U ≤ b) (hv : V ≠ 0 → F.prices C V ≤ b)
    (hz : Z ≠ 0) : F.prices C Z ≤ b + W C * Real.log 2 := by
  let g := F.eval C
  have hp : 0 < g Z := zero_lt_one.trans_le (by simpa using F.mono C _ _ (bounded_blocked.one hz))
  have hb : g Z ≤ g U + g V := (F.mono C _ _ (blocked_of_le h)).trans_eq (map_add g _ _)
  have single (T : Tensor C.leg K) (ht : T ≠ 0 → F.prices C T ≤ b) (hk : g Z ≤ g T * 2) :
      F.prices C Z ≤ b + W C * Real.log 2 := by
    have ht' : 0 < g T := by linarith only [hp,hk]
    have hn : T ≠ 0 := by intro he; rw [he,map_zero] at ht'; exact ht'.false
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_log hp hk) (hw C)
    rw [Real.log_mul ht'.ne' two_ne_zero, mul_add] at hl
    exact hl.trans (add_le_add_left (ht hn) _)
  rcases le_total (g U) (g V) with hs | hs
  · exact single V hv (by linarith only [hb,hs])
  · exact single U hu (by linarith only [hb,hs])

variable (x : ι → ℂ) (y : τ → ℂ) (z : O → ℂ) (hy : ∀ o i, y (f o i) = x i + z o)
include hw hd hy

private theorem values_price (u : O → A.Index → K)
    (hn : ofRaw ((grid f A).replace (values f A u)) ≠ 0) :
    (∀ o, ofRaw (A.replace (u o)) ≠ 0) ∧
    F.prices (Config.of y) (ofRaw ((grid f A).replace (values f A u))) =
      ∑ o, F.prices (Config.of x) (ofRaw (A.replace (u o))) := by
  let D := Config.of y
  let T o := place (f o) (ofRaw (A.replace (u o)))
  rw [values_eq] at hn ⊢
  have ht o : T o ≠ 0 := fun h => hn (Finset.prod_eq_zero (Finset.mem_univ o) h)
  constructor
  · intro o h
    exact ht o (by unfold T; rw [h,place_zero])
  have hp o : 0 < F.eval D (T o) :=
    zero_lt_one.trans_le (by simpa using F.mono D _ _ (bounded_blocked.one (ht o)))
  change W D * Real.log (F.eval D (∏ o, T o)) = _
  rw [map_prod, Real.log_prod (fun o _ => (hp o).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  let C := Config.of x
  exact (F.compatible (C.move (· + z o)) D (f o) (funext fun i => (hy o i).symm) _).symm.trans
    (F.translate hw hd C _ (z o))

/-- The overhead is independent of the tile, the error and the size of the gap. -/
theorem grid_rest_price (E : A.Index → K) {H δ : ℝ} (hδ : 0 ≤ δ)
    (hH : F.prices (Config.of x) (ofRaw A) ≤ H)
    (hgap : ofRaw (A.rest E) ≠ 0 → F.prices (Config.of x) (ofRaw (A.rest E)) ≤ H-δ)
    (hn : ofRaw ((grid f A).rest (grid f (A.replace E)).val) ≠ 0) :
    F.prices (Config.of y) (ofRaw ((grid f A).rest (grid f (A.replace E)).val)) ≤
      Fintype.card O * H - δ + Fintype.card O * (W (Config.of x) + W (Config.of y)) * Real.log 2 := by
  let C := Config.of x
  let D := Config.of y
  let B := H + W C * Real.log 2
  let T := grid f A
  have hb : H ≤ B := le_add_of_nonneg_right (mul_nonneg (hw C) (Real.log_nonneg one_le_two))
  have he : ofRaw (A.replace E) ≠ 0 → F.prices C (ofRaw (A.replace E)) ≤ B :=
    add_price F hw C (replace_le A E) (fun _ => hH) (fun h => (hgap h).trans (sub_le_self H hδ))
  let u (s : Finset O) (o : O) := if o ∈ s then E else A.val
  let P (s : Finset O) := T.rest (values f A (u s))
  let L := Fintype.card O * B - δ
  let M := W D * Real.log 2
  have hm : 0 ≤ M := mul_nonneg (hw D) (Real.log_nonneg one_le_two)
  have phase (s : Finset O) : ofRaw (P s) ≠ 0 → F.prices D (ofRaw (P s)) ≤ L + s.card*M := by
    induction s using Finset.induction_on with
    | empty =>
      intro hn'
      obtain ⟨w, hw'⟩ := (Tensor.nonzero_iff _).mp hn'
      exfalso
      apply hw'
      change T.val w - values f A (u ∅) w = 0
      rw [show u ∅ = fun _ => A.val by funext o; simp [u]]
      exact sub_self _
    | insert j s hj ih =>
      intro hn'
      let v := Function.update (u s) j (A.val - E)
      let Q := T.replace (values f A v)
      have hu : u (insert j s) = Function.update (u s) j E := by
        funext o
        by_cases h : o = j
        · subst o; simp [u]
        · simp [u,h]
      have hv : values f A (u s) - values f A (u (insert j s)) = values f A v := by
        rw [hu, values_sub, show u s j = A.val by simp [u,hj]]
      have hs : ofRaw (P (insert j s)) ≤ ofRaw (P s) + ofRaw Q := by
        apply Tensor.restricts.mpr
        refine Raw.restr_of_sum (fun _ => id) (fun _ => id) fun w => ?_
        change T.val w - values f A (u (insert j s)) w =
          T.val w - values f A (u s) w + values f A v w
        rw [← hv, Pi.sub_apply]
        abel
      have hq (hq' : ofRaw Q ≠ 0) : F.prices D (ofRaw Q) ≤ L + s.card*M := by
        obtain ⟨hl,hprice⟩ := values_price f A F hw hd x y z hy v hq'
        have ho (o : O) : F.prices C (ofRaw (A.replace (v o))) ≤ B - if o=j then δ else 0 := by
          have hn'' := hl o
          by_cases h : o = j
          · subst o
            rw [if_pos rfl]
            rw [show v j = A.val - E by simp [v]] at hn'' ⊢
            exact (hgap hn'').trans (sub_le_sub_right hb δ)
          rw [if_neg h, sub_zero]
          by_cases h' : o ∈ s
          · rw [show v o = E by simp [u,v,h,h']] at hn'' ⊢
            exact he hn''
          rw [show v o = A.val by simp [u,v,h,h']]
          exact hH.trans hb
        refine (hprice.le.trans (Finset.sum_le_sum fun o _ => ho o)).trans ?_
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm)
      refine (add_price F hw D hs ih hq hn').trans_eq ?_
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      unfold M
      ring
  have h : P Finset.univ = (grid f A).rest (grid f (A.replace E)).val := by
    unfold P
    rw [show u Finset.univ = fun _ => E by funext o; simp [u]]
    rfl
  have hx := phase Finset.univ
  rw [h,Finset.card_univ] at hx
  refine (hx hn).trans_eq ?_
  unfold L B M C D
  ring

end
end ZilberPink.Spectrum.Parity
