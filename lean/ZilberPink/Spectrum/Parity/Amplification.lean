import ZilberPink.Spectrum.Parity.Grid
import ZilberPink.Spectrum.Square.Scaffold
import ZilberPink.Spectrum.Parity.Network

/-!
# Counting exact shared factors of a tensor

The decomposition must preserve basis norms. Mutual linear
restriction would be too weak. We allow only products and
bijective reindexings to specify the shared binary factors.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
open Tensor
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {K : Type*} [Field K] [NumberField K] [Scaling K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (x : J → ℂ) (n : ℕ)

inductive Carries : Raw J K → ℕ → Prop
  | base (X) : Carries X 0
  | bit (S : Finset J) (hs : S.Nonempty) : Carries (Scaffold.label K 2 S) 1
  | times {X Y k l} (h : Carries X k) (h' : Carries Y l) : Carries (X.times Y) (k+l)
  | relabel {X Y k} (h : Carries X k) (e : Y.Relabel X) : Carries Y k

def cell (o : Origin J n) (i : J) := edge i o

/-- A common upper bound on the log norm cost of checking one
bit on any nonempty subset of the input legs. -/
def logCost (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) : ℝ :=
  (Fintype.card J * ((Fintype.card (Check J n):ℝ) - Fintype.card (Origin J n)) -
    Fintype.card (Check J n)) * (Real.log 2 / 2)

def overhead (v : Places K) (c : ℝ) := match v with
  | .inl _ => c
  | .inr _ => 0

def Amplifies (X : Raw J K) (k : ℕ) : Prop :=
  ∃ Y : Raw (Check J n) K, ofRaw Y ≠ 0 ∧
    Fintype.card (Origin J n) * F.prices (Config.of x) (ofRaw X) ≤
      F.prices (Config.of (position' x)) (ofRaw Y) ∧
    ∀ v, (Scaled.placesNorm v).Contracts (grid (cell n) X) Y
      (Real.exp (overhead v (k * logCost J n)))

omit [NumberField K] [Scaling K] in
private theorem copy_nonzero (X : Raw J K) (hX : ofRaw X ≠ 0) (o : Origin J n) :
    ofRaw (Raw.merge (cell n o) X) ≠ 0 := by
  obtain ⟨u,hu⟩ := (nonzero_iff X).mp hX
  exact (nonzero_iff _).mpr ⟨fun _ j => u j,hu⟩

omit [Scaling K] in
private theorem eval_ne_zero (C : Config ℂ) (X : Tensor C.leg K) (hX : X ≠ 0) :
    F.eval C X ≠ 0 := by
  have h := F.mono C _ _ (OrderKind.modular.of_le (bounded.one hX))
  rw [map_one] at h
  exact (zero_lt_one.trans_le h).ne'

include hw hd in
theorem amplify_base (X : Raw J K) (hX : ofRaw X ≠ 0) : Amplifies F x n X 0 := by
  let C := Config.of (position' (n:=n) x)
  let Y := grid (cell n) X
  have he : F.eval C (ofRaw Y) = ∏ o, F.eval C (ofRaw (Raw.merge (cell n o) X)) := by
    rw [show ofRaw Y = _ from stack_eq _,map_prod]
  have hp (o) := eval_ne_zero F C _ (copy_nonzero n X hX o)
  have hy : ofRaw Y ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact (Finset.prod_ne_zero_iff.mpr (fun o _ => hp o)) he.symm
  refine ⟨Y,hy,?_,fun v => ?_⟩
  · have hm (o) : F.prices C (ofRaw (Raw.merge (cell n o) X)) =
        F.prices (Config.of x) (ofRaw X) := by
      have ha := F.compatible ((Config.of x).move (· + position x o)) C (cell n o)
        (funext fun j => ((position_edge x j o).trans (add_comm _ _)).symm) (ofRaw X)
      exact ha.symm.trans (F.translate hw hd _ _ _)
    change _ ≤ W C * Real.log (F.eval C (ofRaw Y))
    rw [he,Real.log_prod (fun o _ => hp o), Finset.mul_sum]
    change _ ≤ ∑ o, F.prices C (ofRaw (Raw.merge (cell n o) X))
    simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]
  have h : overhead v 0 = 0 := by cases v <;> rfl
  rw [Nat.cast_zero, zero_mul, h, Real.exp_zero]
  exact LocalNorm.Contracts.relabel _ (.refl _)

omit [NumberField K] [Scaling K] [Nontrivial J] in
theorem grid_relabel {X Y : Raw J K} (h : X.Relabel Y) :
    (grid (cell n) X).Relabel (grid (cell n) Y) := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun c => Equiv.piCongrRight fun o => Equiv.piCongrRight
      fun j : {j // cell n o j = c} => e j,fun u => ?_⟩
  exact Finset.prod_congr rfl fun o _ => he (fun j => u (cell n o j) o ⟨j,rfl⟩)

variable {F x n} {A B : Raw J K} {k l : ℕ}

theorem Amplifies.relabel (h : Amplifies F x n A k) (he : B.Relabel A) : Amplifies F x n B k := by
  obtain ⟨Z,hz,hp,hv⟩ := h
  refine ⟨Z,hz,?_,fun v => (hv v).congr (grid_relabel n he) (.refl Z)⟩
  rwa [eq_iff.mpr he.same]

omit [Scaling K] in
private theorem prices_mul (F : ModularFamily K W) (C : Config ℂ)
    {a b : Tensor C.leg K} (ha : a ≠ 0) (hb : b ≠ 0) :
    F.prices C (a*b) = F.prices C a + F.prices C b := by
  unfold SpectralFamily.prices
  rw [map_mul,Real.log_mul (eval_ne_zero F C a ha) (eval_ne_zero F C b hb),mul_add]

theorem Amplifies.times (h : Amplifies F x n A k) (h' : Amplifies F x n B l)
    (ha : ofRaw A ≠ 0) (hb : ofRaw B ≠ 0) : Amplifies F x n (A.times B) (k+l) := by
  obtain ⟨Y,hy,hp,hv⟩ := h
  obtain ⟨Z,hz,hq,hu⟩ := h'
  let C := Config.of (position' (n:=n) x)
  refine ⟨Y.times Z,?_,?_,fun v => ?_⟩
  · intro he
    have hh := congrArg (F.eval C) he
    rw [Tensor.times,map_mul,map_zero] at hh
    exact mul_ne_zero (eval_ne_zero F C _ hy) (eval_ne_zero F C _ hz) hh
  · rw [Tensor.times,Tensor.times,prices_mul F (Config.of x) ha hb,prices_mul F C hy hz,mul_add]
    exact add_le_add hp hq
  have hsum (c d) : overhead v (c+d) = overhead v c + overhead v d := by cases v <;> simp [overhead]
  rw [Nat.cast_add,add_mul,hsum,Real.exp_add]
  exact ((hv v).times (hu v) (Real.exp_pos _).le).congr (grid_times _ A B) (.refl _)

end
end ZilberPink.Spectrum.Parity

/-!
## Checking shared factors simultaneously

Use the same box for all the factors. One check's error can
depend on every register, including the other shared factors.
The transfer bounds hold with precisely these spectators.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
open Tensor
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {K : Type*} [Field K] [NumberField K] [Scaling K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (x : J → ℂ) (n : ℕ)

omit [Scaling K] in
theorem bit_price (S : Finset J) [Nonempty ↥S] :
    F.prices (Config.of x) (ofRaw (Scaffold.label K 2 S)) =
      W (Config.of (fun u : Bool × ↥S => x u.2)) * Real.log 2 := by
  let f : Bool × ↥S → J := fun u => u.2
  have h : Finset.univ.image f = S := by
    ext j
    constructor
    · rintro hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact u.2.property
    intro hj
    exact Finset.mem_image.mpr ⟨(false,⟨j,hj⟩),by simp,rfl⟩
  have he := Code.shared_price F f x
  rw [h] at he
  unfold Scaffold.label
  rw [eq_iff.mpr (Raw.merge_shared (fun i : ↥S => i.val)), Finset.univ_eq_attach,
    Finset.attach_image_val]
  exact he

/-- The positions in the plane need not be distinct. The rank
function for the sweep is a coordinate in the *abstract* box. -/
def ports (S : Finset J) : ↥S → Origin J n → Check J n := edge ∘ Subtype.val

omit [Nontrivial J] [Fintype J] in
private theorem port_inj (S : Finset J) (j : ↥S) : Function.Injective (ports n S j) :=
  edge_injective _

private theorem moment_cost (S : Finset J) :
    Real.sqrt ((2:ℝ)^Fintype.card (External (ports n S)) / 2^Fintype.card (Check J n)) ≤
      Real.exp (logCost J n) := by
  let E := Fintype.card (External (ports n S))
  let C := Fintype.card (Check J n)
  let M := Fintype.card (Origin J n)
  have hc : M ≤ C := by have := card_gap J n; omega
  have he : C * Fintype.card ↥S = M * Fintype.card ↥S + E :=
    card_external _ (port_inj n S)
  have hu : (E:ℝ) ≤ Fintype.card J * ((C:ℝ) - M) := by
    have ha : (C:ℝ) * S.card = (M:ℝ) * S.card + E := by
      rw [Fintype.card_coe] at he
      exact_mod_cast he
    have hb : (S.card:ℝ) ≤ Fintype.card J := by exact_mod_cast S.card_le_univ
    linarith only [ha,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Nat.cast_le.mpr hc : (M:ℝ) ≤ C))]
  change Real.sqrt ((2:ℝ)^E / 2^C) ≤ Real.exp ((Fintype.card J * ((C:ℝ)-M) - C) * (Real.log 2 / 2))
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_right hu (Real.log_pos one_lt_two).le]

private theorem contracts_le {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type*} [Field L]
    {N : LocalNorm ι L} {X Y : Raw ι L} {c d : ℝ} (h : N.Contracts X Y c) (hd : c ≤ d) :
    N.Contracts X Y d := by
  intro D E
  obtain ⟨E',hr,he⟩ := h D E
  exact ⟨E',hr,he.trans (mul_le_mul_of_nonneg_right hd (N.nonneg _))⟩

include hw hd hm in
theorem amplify_bit (S : Finset J) (hs : S.Nonempty) :
    Amplifies F x n (Scaffold.label K 2 S) 1 := by
  letI : Nonempty ↥S := hs.to_subtype
  let e := ports n S
  letI : Nontrivial (External e) := external_nontrivial J (Subtype.val : ↥S → J) n
  let r := fun i : ↥S => rank (n:=n) (i:J)
  have hr : ∀ i o j, j ≠ i → r i (e j o) < r i (e i o) :=
    fun i o j h => edge_decreases i.val o j.val (fun he => h (Subtype.ext he))
  have hi := port_inj n S
  refine ⟨output e K, output_nonzero e K hi r hr, ?_, fun v => ?_⟩
  · rw [bit_price F x S, ← mul_assoc]
    exact output_price e hi r hr F hw hd hm (fun j => x j) (position x) (position' x)
      (fun j o => position_edge x j o)
  let a := Classical.arbitrary ↥S
  have h := test_restores e K hi a (r a) (hr a)
  have he := grid_shared (K:=K) (cell n) S
  rw [Nat.cast_one, one_mul]
  cases v with
  | inl v =>
    exact (contracts_le (h.archimedean v.embedding) (moment_cost n S)).congr he (.refl _)
  | inr v =>
    rw [overhead, Real.exp_zero]
    exact (h.maximum _ (Scaled.ultra v)).congr he (.refl _)

include hw hd hm in
theorem amplify {X : Raw J K} {k : ℕ} (h : Carries X k) (hX : ofRaw X ≠ 0) :
    Amplifies F x n X k := by
  induction h with
  | base X => exact amplify_base F hw hd x n X hX
  | bit S hs => exact amplify_bit F hw hd hm x n S hs
  | times _ _ ih ih' =>
    rw [Tensor.times] at hX
    have ha := left_ne_zero_of_mul hX
    have hb := right_ne_zero_of_mul hX
    exact (ih ha).times (ih' hb) ha hb
  | relabel _ he ih =>
    rw [eq_iff.mpr he.same] at hX
    exact (ih hX).relabel he

end
end ZilberPink.Spectrum.Parity
