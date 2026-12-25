import ZilberPink.ArithmeticJets.Wires
import ZilberPink.ThermalCloud
import ZilberPink.ArithmeticJets.Programs
import ZilberPink.ArithmeticJets.Rows

/-!
# Padded registers for the two signs of the shear

Bound total and heated log dimensions separately. Apply the
marked permutation after doubling so both signs use the same
covector. See Appendix A of the manuscript for the experiment.
-/

namespace ZilberPink.CauchyGate.WireProgram.Cloud

open Trace Entropy FrameTaylor
noncomputable section

/-- Four endpoints share a common multiset of temperatures. For one
external register reserve a pair of upper-digit groups for each
endpoint. Three of the pairs serve solely as padding. -/
abbrev Digits (D : Type) (k N : ℕ) := Fin N → Wire D → ZMod (2^k)
abbrev Low (D : Type) (k N : ℕ) := Fin N → Wire D → Fin (2^k)
abbrev Extra (D : Type) (s N : ℕ) :=
  Digits D s N × (Fin 3 → Digits D s N × Digits D s N)
abbrev Slots (D : Type) (s N : ℕ) := Fin 4 → Digits D s N × Digits D s N

/-- The seven padding groups accompany the actual upper reading.
The dormant lower digits are always left in their own factor. -/
def separate (D : Type) (t s N : ℕ) : Digits D (t+s) N ≃ Low D t N × Digits D s N where
  toFun p := (fun i j => ((labelEquiv t s).symm (p i j)).2,
    fun i j => ((labelEquiv t s).symm (p i j)).1)
  invFun p i j := labelEquiv t s (p.2 i j,p.1 i j)
  left_inv p := funext fun _ => funext fun _ => (labelEquiv t s).apply_symm_apply _
  right_inv p := by simp

def arrange (H : Type) (k : Fin 4) :
    H × (H × (Fin 3 → H × H)) ≃ (Fin 4 → H × H) where
  toFun p := (Fin.cons (p.1,p.2.1) p.2.2) ∘ Equiv.swap 0 k
  invFun a := ((a k).1,(a k).2,Fin.tail (a ∘ Equiv.swap 0 k))
  left_inv p := by
    have h (a : Fin 4 → H × H) : (a ∘ Equiv.swap 0 k) ∘ Equiv.swap 0 k = a :=
      funext fun i => by simp
    simp [h]
  right_inv a := by
    have h : (a ∘ Equiv.swap 0 k) 0 = a k := by simp
    change (Fin.cons (a k) (Fin.tail (a ∘ Equiv.swap 0 k))) ∘ Equiv.swap 0 k = a
    rw [← h,Fin.cons_self_tail]
    funext i
    simp

def endpoint (D : Type) (t s N : ℕ) (k : Fin 4) :
    Digits D (t+s) N × Extra D s N ≃ Low D t N × Slots D s N :=
  ((separate D t s N).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (arrange _ k)))

theorem endpoint_reading {D : Type} {t s N : ℕ} (k : Fin 4)
    (p : Digits D (t+s) N) (q : Extra D s N) :
    (endpoint D t s N k (p,q)).1 = (separate D t s N p).1 ∧
      (endpoint D t s N k (p,q)).2 k = ((fun i => upperLabels (p i)),q.1) := by
  refine ⟨rfl,?_⟩
  change (Fin.cons ((separate D t s N p).2,q.1) q.2 : Slots D s N) (Equiv.swap 0 k k) = _
  rw [Equiv.swap_apply_right,Fin.cons_zero]
  congr 1
  funext i j
  change ((labelEquiv t s).symm (p i j)).1 = Entropy.upper (t := t) (s := s) (p i j)
  obtain ⟨⟨x,y⟩,he⟩ := (labelEquiv t s).surjective (p i j)
  rw [← he,Equiv.symm_apply_apply,upper_labelEquiv]

end
end ZilberPink.CauchyGate.WireProgram.Cloud

namespace ZilberPink.CauchyGate.WireProgram.Cloud

open Trace Entropy FrameTaylor
noncomputable section
set_option synthInstance.maxSize 4096

/-- There is one active external register. A rectangle has one
further external register with its own pair of mode blocks. -/
abbrev Passive (D : Type) (t s N d c : ℕ) :=
  Extra D s N × (Fin c → Digits D (t+s) N × Extra D s N × (Fin d ⊕ Fin d))
abbrev Register (D : Type) (t s N d c : ℕ) := States D t s N × Passive D t s N d c
abbrev Index (D : Type) (t s N d c : ℕ) :=
  Modes (Register D t s N d c) d ⊕ Modes (Register D t s N d c) d

variable (D : Type) [Fintype D] [DecidableEq D] (t s N d c : ℕ)

omit [DecidableEq D] in
theorem wire_card : Fintype.card (Wire D) = 2*(Fintype.card D+1) := by simp [Wire]

theorem digits_card : Fintype.card (Digits D s N) = 2^(N * Fintype.card (Wire D) * s) := by
  simp only [Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
  congr 1
  ring

theorem state_card : Fintype.card (States D t s N) = 2^(N * Fintype.card (Wire D) * (2*(t+s))) := by
  simp only [States,Pair,Reg,Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    ZMod.card,← pow_add,← pow_mul]
  congr 1
  ring

theorem extra_card : Fintype.card (Extra D s N) = 2^(N * Fintype.card (Wire D) * (7*s)) := by
  simp only [Extra,Digits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ← pow_add,← pow_mul]
  congr 1
  ring

/-- Exact dimension of the doubled gate on the padded register.
Use c=0 for a swap and c=1 for a rectangle. -/
theorem index_card : Fintype.card (Index D t s N d c) =
    (2*d)^(c+1) * 2^(N * Fintype.card (Wire D) * ((t+s)+(c+1)*(t+8*s))) := by
  unfold Index Modes Register Passive Extra Digits States Pair Reg Label
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,ZMod.card,
    ← two_mul,mul_pow,← pow_mul]
  ring

end
end ZilberPink.CauchyGate.WireProgram.Cloud

namespace ZilberPink.CauchyGate.WireProgram.Cloud

open Trace Entropy FrameTaylor
noncomputable section

set_option synthInstance.maxSize 4096

/-- One cold group contains the entire main register, all lower
digits, and the modes. Each pair in each external padding slot
contributes two possible vertical placements. -/
abbrev Channel (c : ℕ) := Fin (c+1) × Fin 4 × Bool

def placement {c : ℕ} (y : Channel c → ℝ) : Option (Channel c) → ℝ := fun i => i.elim 0 y

variable (D : Type) [Fintype D] [DecidableEq D] (t s N d c : ℕ)

def logDim : Option (Channel c) → ℝ
  | none => (c+1 : ℕ)*Real.log (2*(d:ℝ)) +
      (N * Fintype.card (Wire D) * ((t+s)+(c+1)*t) : ℕ) * Real.log 2
  | some _ => Real.log (Fintype.card (Digits D s N) : ℝ)

def heated (y : Channel c → ℝ) :=
  ∑ j ∈ Finset.univ.filter (fun j => placement y j ≠ 0), logDim D t s N d c j

theorem channel_card : Fintype.card (Channel c) = (c+1)*8 := by simp [Channel]

theorem index_log (hd : 0 < d) :
    Real.log (Fintype.card (Index D t s N d c) : ℝ) =
      (c+1 : ℕ)*Real.log (2*(d:ℝ)) +
      (N * Fintype.card (Wire D) * ((t+s)+(c+1)*(t+8*s)) : ℕ) * Real.log 2 := by
  rw [index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]

theorem active_sum : ∑ j : Channel c, logDim D t s N d c (some j) =
    (N * Fintype.card (Wire D) * ((c+1)*8*s) : ℕ) * Real.log 2 := by
  simp only [logDim,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,channel_card,
    digits_card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  ring

theorem logDim_nonneg (hd : 0 < d) (j : Option (Channel c)) : 0 ≤ logDim D t s N d c j := by
  cases j with
  | some j => exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Digits D s N))
  | none =>
    have h : 0 ≤ Real.log (2*(d:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*d by omega))
    unfold logDim
    positivity

theorem sum_logDim (hd : 0 < d) : ∑ j, logDim D t s N d c j =
    Real.log (Fintype.card (Index D t s N d c) : ℝ) := by
  rw [Fintype.sum_option,active_sum,index_log D t s N d c hd,logDim]
  push_cast
  ring

theorem heated_le (hd : 0 < d) (y : Channel c → ℝ) :
    heated D t s N d c y ≤ (N * Fintype.card (Wire D) * ((c+1)*8*s) : ℕ) * Real.log 2 := by
  rw [heated,Finset.sum_filter,Fintype.sum_option,← active_sum D t s N d c]
  simp only [placement,Option.elim_none,ne_eq,not_true_eq_false,ite_false,zero_add]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact logDim_nonneg D t s N d c hd _

end
end ZilberPink.CauchyGate.WireProgram.Cloud

namespace ZilberPink.CauchyGate.WireProgram.Cloud

open Trace Entropy FrameTaylor
noncomputable section

open Filter Thermal
set_option synthInstance.maxSize 4096
variable (D : Type) [Fintype D] [DecidableEq D] (t s n c : ℕ)

/-- The factor nB cancels exactly, even before passing to the
cloud limit. No term involving t or the mode length remains. -/
theorem heated_budget (hn : 0 < n) {B d : ℕ} (hB : 0 < B) (hd : 0 < d)
    (y : Channel c → ℝ) :
    (temperature n B)^2 * heated D t s (n*B) d c y ≤
      (Fintype.card (Wire D) * ((c+1)*8*s) : ℕ) * Real.log 2 := by
  have h := mul_le_mul_of_nonneg_left (heated_le D t s (n*B) d c hd y)
    (sq_nonneg (temperature n B))
  have he := temperature_sq (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hB)
  simp only [Nat.cast_mul,← mul_assoc] at h ⊢
  rw [← mul_assoc] at he
  rw [he,one_mul] at h
  exact h

/-- Only the log dimension of the mode blocks costs an error term.
At fixed replica count this is uniform over admissible mode sizes. -/
theorem total_budget (hn : 0 < n) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ d : ℕ, 0 < d → temperature n B * d ≤ a →
      (temperature n B)^2 * Real.log (Fintype.card (Index D t s (n*B) d c) : ℝ) ≤
        (Fintype.card (Wire D) * ((t+s)+(c+1)*(t+8*s)) : ℕ) * Real.log 2 + ε := by
  let w : ℝ := c+1
  have hw : 0 ≤ w := by unfold w; positivity
  have H := negligible_modes (Nat.cast_pos.mpr hn) a w (w*Real.log 2) hw hε
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually H] with B hB h
  intro d hd ha
  have he := temperature_sq (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hB)
  have hm : (temperature n B)^2 * (w * Real.log (2*(d:ℝ))) ≤ ε := by
    refine le_trans ?_ (h d (Nat.cast_nonneg _) ha)
    rw [Real.log_mul (by norm_num) (by positivity),mul_add,add_comm (w*Real.log 2)]
    gcongr
    linarith
  rw [index_log D t s (n*B) d c hd,mul_add]
  rw [show ((↑(c+1):ℝ)) = w by simp [w]]
  refine le_trans (add_le_add_left hm _) ?_
  rw [add_comm ε]
  simp only [Nat.cast_mul,← mul_assoc] at he ⊢
  rw [he,one_mul]

end
end ZilberPink.CauchyGate.WireProgram.Cloud

namespace ZilberPink.CauchyGate.WireProgram.Cloud

open Trace Entropy FrameTaylor
noncomputable section

section

variable {F I : Type} (V : Type)

/-- Passive factors are left fixed throughout every instruction. -/
def extend : Equiv.Perm I →* Equiv.Perm (I × V) where
  toFun e := e.prodCongr (Equiv.refl V)
  map_one' := rfl
  map_mul' _ _ := rfl

def pad (s : List (Instruction F I)) : List (Instruction F (I × V)) :=
  s.map (Sum.map id (extend V))

@[simp] theorem length_pad (s : List (Instruction F I)) : (pad V s).length = s.length :=
  List.length_map ..

theorem eval_pad (u : F → Equiv.Perm I) (s : List (Instruction F I)) :
    Program.eval (fun j => extend V (u j)) (pad V s) = extend V (Program.eval u s) := by
  have h (z : Instruction F I) : Program.letter (fun j => extend V (u j))
      (Sum.map id (extend V) z) = extend V (Program.letter u z) := by
    rcases z with ⟨b,j⟩|p
    · cases b <;> simp [Program.letter]
    · rfl
  induction s with
  | nil => simp [pad]
  | cons z s ih =>
    rw [show pad V (z::s) = Sum.map id (extend V) z :: pad V s from rfl,
      Program.eval_cons,h,ih,Program.eval_cons,map_mul]

end

end
end ZilberPink.CauchyGate.WireProgram.Cloud

namespace ZilberPink.CauchyGate.WireProgram.Cloud

open Trace Entropy FrameTaylor
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : FieldOfConstants} [NumberField L]
  (d : ℕ) (g e : Equiv.Perm I)

abbrev Block (I : Type) (d : ℕ) := Modes I d ⊕ Modes I d

def bothRows : Equiv.Perm (Block I d) :=
  (modes I d g⁻¹).sumCongr (modes I d g⁻¹)

/-- Act by the marked gate on both blocks *after* doubling. Reversing
a program with the marked instruction already included would give
the wrong order and sign in the second block. -/
def directed (V : Matrix (Block I d) (Block I d) L) :=
  V.submatrix (bothRows d g) (Equiv.refl _)

private theorem left_ideal :
    (ideal d e).submatrix (bothRows d g) (Equiv.refl _) =
      Matrix.fromBlocks (register I d (g*e)) 0 0 (register I d (g*e⁻¹)) := by
  have h (u : Equiv.Perm I) : register I d (g*u) =
      (register I d u).submatrix (modes I d g⁻¹) id := by
    rw [map_mul,map_inv]
    exact PEquiv.toMatrix_toPEquiv_mul _ _
  rw [h,h]
  ext (i|i) (j|j) <;> rfl

private theorem right_ideal :
    (ideal d e⁻¹).submatrix (Equiv.refl _) (bothRows d g) =
      Matrix.fromBlocks (register I d (g*e)⁻¹) 0 0 (register I d (g*e⁻¹)⁻¹) := by
  have h (u : Equiv.Perm I) : register I d (g*u)⁻¹ =
      (register I d u⁻¹).submatrix id (modes I d g⁻¹) := by
    rw [mul_inv_rev,map_mul]
    exact PEquiv.mul_toMatrix_toPEquiv _ _
  rw [h,h]
  ext (i|i) (j|j) <;> rfl

variable {S : Finset L} {b : NumberField.FinitePlace L → ℝ} {E C H : ℝ} {Q k l : ℕ}
    (V : Matrix (Block I d) (Block I d) L)

theorem directed_price (h : PlaceBounds S b E C H Q k d l V) (hv : V.det = 1) :
    PlaceBounds S b E C H Q k d l (directed d g V) ∧ (directed d g V).det = 1 := by
  refine ⟨h.relabel _ _,?_⟩
  change (V.submatrix (bothRows d g) id).det = 1
  rw [Matrix.det_permute,bothRows,Equiv.Perm.sign_sumCongr,Int.units_mul_self,hv]
  simp

omit [NumberField L] in
theorem directed_approx (τ : L →+* ℂ) {z R : ℝ}
    (ha : Approx z R (ideal d e) (V.map τ)) (hb : Approx z R (ideal d e⁻¹) ((V⁻¹).map τ)) :
    Approx z R (Matrix.fromBlocks (register I d (g*e)) 0 0 (register I d (g*e⁻¹)))
      ((directed d g V).map τ) ∧
    Approx z R (Matrix.fromBlocks (register I d (g*e)⁻¹) 0 0 (register I d (g*e⁻¹)⁻¹))
      (((directed d g V)⁻¹).map τ) := by
  rw [directed,Matrix.inv_submatrix_equiv,← left_ideal,← right_ideal]
  exact ⟨ha.relabel _ _,hb.relabel _ _⟩

end
end ZilberPink.CauchyGate.WireProgram.Cloud

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Trace Entropy FrameTaylor
noncomputable section
open RiemannCover ArithmeticFrame Matrix
set_option synthInstance.maxSize 4096
local instance {D : Type} {t s N d c : ℕ} : DecidableEq (Passive D t s N d c) := Classical.decEq _

variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
  [Fintype D] [DecidableEq D] [Fintype T]
  (B : Markings W F H D T Γ) (t s : ℕ)
  {P : Finset ℂ} {b : ℕ} {M : Model P b} [PathConnectedSpace M.Ω]
  {G : Type} [Group G] {U : Deck M G} {h : M.IsArithmetic}
  (A : Frame U h) (x : M.Ω) (v : T → List M.Ω) {δ : ℝ} {m b₀ : ℕ}
  {K : FieldOfConstants} [NumberField K] {p q : Finset K} {Q : ℕ}

/-- Pad the loop-add-return program, double its operator, and
apply the marked covector permutation to both blocks. A single
determinant-one matrix realizes the two directions at every
admissible reading with the height slope of the bare shear. -/
theorem directed_bounds (X : B.State) (HE : Program.Estimates A x v δ m b₀ p q Q) :
    ∃ (L : FieldOfConstants) (_ : NumberField L) (hKL : K ≤ L)
      (b : NumberField.FinitePlace L → ℝ) (E C Z : ℝ),
      (∀ w, 1 ≤ b w) ∧ Function.HasFiniteMulSupport b ∧ 0 ≤ E ∧ 0 ≤ C ∧ 1 ≤ Z ∧
      let e := (IntermediateField.inclusion hKL).toRingHom
      ∀ (N d c : ℕ) (ρ : G →* Equiv.Perm (States D t s N)),
      let W := Passive D t s N d c
      let f := pointedCode B t s N
      let k := f.length * (b₀+1)
      let g := extend W (pointedRow B X t s N)
      let Z' := Program.matrix A x v ((extend W).comp ρ) (pad W f) m d
      ∃ V : Matrix (Index D t s N d c) (Index D t s N d c) L,
        V.map (algebraMap L ℂ) = Z'.submatrix (bothRows d g) id ∧ V.det = 1 ∧
        PlaceBounds (factors (p.image e) (q.image e)) b E C (coordinateCost p q) Q k d (m*d) V ∧
        ∀ r : Reading M x v δ m,
          let τ := r.σ.toRingHom.comp (algebraMap L ℂ)
          let u := extend W (Program.eval (fun j => ρ (r.label U j)) f)
          Approx ((1/2:ℝ)^d) (1+cost (Z^k))
            (fromBlocks (register _ d (g*u)) 0 0 (register _ d (g*u⁻¹))) (V.map τ) ∧
            Approx ((1/2:ℝ)^d) (1+cost (Z^k))
              (fromBlocks (register _ d (g*u)⁻¹) 0 0 (register _ d (g*u⁻¹)⁻¹)) ((V⁻¹).map τ) := by
  obtain ⟨L,hL,hKL,b,E,C,Z,hb,hf,hE,hC,hZ,H⟩ := HE
  haveI := hL
  refine ⟨L,hL,hKL,b,E,C,Z,hb,hf,hE,hC,hZ,?_⟩
  intro e N d c ρ W' f k g U'
  obtain ⟨V,hV,hV',hd,hp,hR⟩ := H _ ((extend W').comp ρ) (pad W' f) d
  rw [length_pad] at hp hR
  obtain ⟨hb',hd'⟩ := directed_price d g V hp hd
  refine ⟨directed d g V,?_,hd',hb',fun r => ?_⟩
  · exact congrArg (fun T => T.submatrix (bothRows d g) id) hV
  have hh := hR r
  simp only [MonoidHom.comp_apply,eval_pad] at hh
  exact directed_approx d g _ V _ hh.1 hh.2

end
end ZilberPink.CauchyGate.WireProgram.Cloud
