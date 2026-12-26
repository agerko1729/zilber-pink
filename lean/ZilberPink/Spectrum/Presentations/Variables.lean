import ZilberPink.Spectrum.Presentations.Gap

/-!
# A scalar multiple of a partial permutation

Transfer the coordinates in the image of one embedding to the
image of another. All other inputs are ignored and all other
outputs are zero.
-/

namespace ZilberPink.Spectrum.Raw
open Classical Adelic.Operator
noncomputable section
variable {X Y Z : Type} [Fintype Z] (u : Z ↪ X) (v : Z ↪ Y) (c : ℂ)

def carry : Matrix X Y ℂ := fun i j => ∑ z, if u z = i ∧ v z = j then c else 0

@[simp] theorem carry_apply (z : Z) (j : Y) :
    carry u v c (u z) j = if v z = j then c else 0 := by
  simp [carry,u.injective.eq_iff,ite_and]

theorem carry_off (i : X) (j : Y) (hi : i ∉ Set.range u) : carry u v c i j = 0 := by
  have hh (z : Z) : u z ≠ i := fun hz => hi ⟨z,hz⟩
  simp [carry,hh]

private theorem carry_swap (i : X) (j : Y) : carry u v c i j = carry v u c j i := by
  simp only [carry,and_comm]

@[simp] theorem carry_col (i : X) (z : Z) :
    carry u v c i (v z) = if u z = i then c else 0 := by
  rw [carry_swap,carry_apply]

theorem carry_col_off (i : X) (j : Y) (hj : j ∉ Set.range v) : carry u v c i j = 0 := by
  rw [carry_swap,carry_off v u c j i hj]

variable [Fintype Y] (f : Y → ℂ)

@[simp] theorem carry_mulVec_apply (z : Z) : (carry u v c).mulVec f (u z) = c*f (v z) := by
  simp [Matrix.mulVec,dotProduct,ite_mul]

theorem carry_mulVec_off (i : X) (hi : i ∉ Set.range u) : (carry u v c).mulVec f i = 0 := by
  simp [Matrix.mulVec,dotProduct,carry_off u v c i _ hi]

theorem carry_bound [Fintype X] {b : ℝ} (hb : ‖c‖ ≤ b) : ComplexBound (carry u v c) b := by
  intro f
  change (∑ i, ‖(carry u v c).mulVec f i‖^2) ≤ _
  have he : (∑ i ∈ Finset.univ.map u, ‖(carry u v c).mulVec f i‖^2) =
      ∑ i, ‖(carry u v c).mulVec f i‖^2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hn : i ∉ Set.range u := by simpa using hi
    simp [carry_mulVec_off u v c f i hn]
  have hf : (∑ j ∈ Finset.univ.map v, ‖f j‖^2) ≤ ∑ j, ‖f j‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [← he,Finset.sum_map]
  simp only [carry_mulVec_apply,norm_mul,mul_pow,← Finset.mul_sum]
  rw [Finset.sum_map] at hf
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb 2) hf (by positivity) (sq_nonneg b)

end
end ZilberPink.Spectrum.Raw

/-!
## Transporting one common block

A scalar map between copies of the same generator can be
implemented on the cloud by partial coordinate permutations.
Only one leg carries the scalar.
-/

namespace ZilberPink.Spectrum.Raw
open Matrix Adelic.Operator
noncomputable section
variable {κ X Y : Type} (D E : κ → Type)
    (P : Matrix X (∀ j, D j) ℂ) (Q : Matrix Y (∀ j, E j) ℂ)

/-- The selected rows of the source and the selected columns
of the target meet copies of a common block, with zeroes elsewhere. -/
structure Transition where
  Z : Type
  L : κ → Type
  [finiteZ : Fintype Z]
  [finiteL : ∀ j, Fintype (L j)]
  u : Z ↪ X
  v : Z ↪ Y
  p : ∀ j, L j ↪ D j
  q : ∀ j, L j ↪ E j
  left_zero : ∀ z y, (∃ j, y j ∉ Set.range (p j)) → P (u z) y = 0
  right_zero : ∀ r (t : ∀ j, L j), r ∉ Set.range v → Q r (fun j => q j (t j)) = 0
  agree : ∀ z (t : ∀ j, L j), P (u z) (fun j => p j (t j)) = Q (v z) (fun j => q j (t j))

attribute [instance] Transition.finiteZ Transition.finiteL

namespace Transition
variable {D E P Q} (T : Transition D E P Q) (c : ℂ)

def row : Matrix Y X ℂ := carry T.v T.u c

variable [DecidableEq κ] (k : κ)

def map (j : κ) : Matrix (D j) (E j) ℂ := carry (T.p j) (T.q j) (if j = k then c else 1)

variable [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

theorem map_bound_at {b : ℝ} (hc : ‖c‖ ≤ b) (j : κ) :
    ComplexBound (T.map c k j) (if j = k then b else 1) := by
  apply carry_bound
  split_ifs <;> simp [hc]

theorem map_bound {b : ℝ} (hb : 1 ≤ b) (hc : ‖c‖ ≤ b) (j : κ) :
    ComplexBound (T.map c k j) b := by
  apply carry_bound
  split_ifs <;> simp [hc,hb]

variable [Fintype κ] [Fintype X]

omit [∀ j, Fintype (D j)] in
theorem contract (r : Y) (y : ∀ j, D j) :
    ∑ x, (∏ j, T.map c k j (y j) (x j)) * Q r x = (T.row c * P) r y := by
  classical
  have hr z : (T.row c * P) (T.v z) y = c * P (T.u z) y :=
    carry_mulVec_apply T.v T.u c (P.col y) z
  have ho (h : r ∉ Set.range T.v) : (T.row c * P) r y = 0 :=
    carry_mulVec_off T.v T.u c (P.col y) r h
  by_cases hy : ∃ j, y j ∉ Set.range (T.p j)
  · have he (x : ∀ j, E j) : ∏ j, T.map c k j (y j) (x j) = 0 := by
      obtain ⟨j,hj⟩ := hy
      exact Finset.prod_eq_zero (Finset.mem_univ j) (carry_off _ _ _ _ _ hj)
    simp only [he,zero_mul,Finset.sum_const_zero]
    by_cases h : r ∈ Set.range T.v
    · obtain ⟨z,rfl⟩ := h
      rw [hr,T.left_zero z y hy,mul_zero]
    exact (ho h).symm
  push Not at hy
  choose t ht using hy
  let w := fun j => T.q j (t j)
  have he (x : ∀ j, E j) : ∏ j, T.map c k j (y j) (x j) = if w = x then c else 0 := by
    simp only [map,← ht,carry_apply,Fintype.prod_ite_zero,← funext_iff]
    simp [w]
  simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  by_cases h : r ∈ Set.range T.v
  · obtain ⟨z,rfl⟩ := h
    rw [hr,← funext ht,T.agree]
  rw [ho h,show Q r w = 0 from T.right_zero r t h,mul_zero]

end Transition
end
end ZilberPink.Spectrum.Raw

/-!
## Variables with the same generator

Two presentations may use different numbers of variables of
each type. A transition from one copy to another of the same
type simply relabels columns.
-/

namespace ZilberPink.Spectrum.Presentation
open Function
noncomputable section
variable {κ K : Type} [Fintype κ] [DecidableEq κ] [Fintype K]
    (X : K → Type) (D : K → κ → Type) [∀ i, Fintype (X i)] [∀ i j, Fintype (D i j)]
    (A : ∀ t, Matrix (X t) (∀ j, D t j) ℂ)
    (μ ν : K → Type) [∀ t, Fintype (μ t)] [∀ t, Fintype (ν t)]

abbrev Register (X μ : K → Type) := Σ a : Sigma μ, X a.1
abbrev Alphabet (D : K → κ → Type) (μ : K → Type) (j : κ) := Σ a : Sigma μ, D a.1 j

def copies : Matrix (Register X μ) (∀ j, Alphabet D μ j) ℂ :=
  stackRows (fun a : Sigma μ => X a.1) (fun a => D a.1) (fun a => A a.1)

variable [Nonempty κ]

theorem copies_full (ha : ∀ t, Full (A t)) : Full (copies X D A μ) :=
  full_stackRows _ _ _ (fun a => ha a.fst)

abbrev Link (μ ν : K → Type) := Σ t, μ t × ν t

private theorem off_sigma {S : Type} {B : S → Type} {s : S} {z : Sigma B}
    (hz : z ∉ Set.range (Embedding.sigmaMk s : B s ↪ Sigma B)) : z.fst ≠ s := by
  rcases z with ⟨t,y⟩
  rintro rfl
  exact hz ⟨y,rfl⟩

def transfer (l : Link μ ν) :
    Raw.Transition (Alphabet D μ) (Alphabet D ν) (copies X D A μ) (copies X D A ν) where
  Z := X l.fst
  L := D l.fst
  finiteZ := inferInstance
  finiteL := fun _ => inferInstance
  u := Embedding.sigmaMk (β:=fun a : Sigma μ => X a.1) (⟨l.fst,l.snd.1⟩ : Sigma μ)
  v := Embedding.sigmaMk (β:=fun a : Sigma ν => X a.1) (⟨l.fst,l.snd.2⟩ : Sigma ν)
  p := fun j => Embedding.sigmaMk (β:=fun a : Sigma μ => D a.1 j) (⟨l.fst,l.snd.1⟩ : Sigma μ)
  q := fun j => Embedding.sigmaMk (β:=fun a : Sigma ν => D a.1 j) (⟨l.fst,l.snd.2⟩ : Sigma ν)
  left_zero z y hy := by
    obtain ⟨j,hj⟩ := hy
    exact stackRows_off (fun a : Sigma μ => X a.1) (fun a => D a.1) (fun a => A a.1)
      ⟨l.fst,l.snd.1⟩ z y j (off_sigma hj)
  right_zero r t hr := by
    obtain ⟨i,x⟩ := r
    exact stackRows_off (fun a : Sigma ν => X a.1) (fun a => D a.1) (fun a => A a.1)
      i x (fun j => ⟨⟨l.fst,l.snd.2⟩,t j⟩) (Classical.arbitrary κ) (off_sigma hr).symm
  agree z t := by
    exact (stackRows_at (fun a : Sigma μ => X a.1) (fun a => D a.1) (fun a => A a.1)
        (⟨l.fst,l.snd.1⟩ : Sigma μ) z t).trans
      (stackRows_at (fun a : Sigma ν => X a.1) (fun a => D a.1) (fun a => A a.1)
        (⟨l.fst,l.snd.2⟩ : Sigma ν) z t).symm

end
end ZilberPink.Spectrum.Presentation

/-!
## A bound for scalar combinations of identical blocks

The coefficient bound concerns individual transfers. Neither
the dimension of a block nor the norm of the resulting map of
variable spaces enters the price of the shear.
-/

namespace ZilberPink.Spectrum
noncomputable section
open NumberField Presentation

variable {κ X Y I J V ι : Type} [Fintype ι]
    {D E : κ → Type}
    {P : Matrix X (∀ j, D j) ℂ} {Q : Matrix Y (∀ j, E j) ℂ}
    (T : ι → Raw.Transition D E P Q) (c : ι → ℂ)

namespace Presentation

/-- Each term sends a scalar multiple of one variable to another. -/
def combination : Matrix Y X ℂ := ∑ i, (T i).row (c i)

variable [Fintype X] [Fintype Y]

def Preserves (G : Matrix Y X ℂ) (R : Matrix (I ⊕ V) X ℂ) (S : Matrix (J ⊕ V) Y ℂ) : Prop :=
  ∀ x, (equations R).mulVec x = 0 →
    (equations S).mulVec (G.mulVec x) = 0 ∧
    (S.submatrix Sum.inr id).mulVec (G.mulVec x) = (R.submatrix Sum.inr id).mulVec x

end Presentation

namespace Adelic.Evaluation
variable [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] [Fintype V] [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)

include hd in
theorem gap_combination (hp : Full P) (hq : Full Q)
    (R : Matrix (I ⊕ V) X ℂ) (S : Matrix (J ⊕ V) Y ℂ) (hr : Full R) (hs : Full S)
    (hi : Preserves (combination T c) R S) {b : ℝ} (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) :
    0 ≤ U.directedGap ht hw h v d D E (R*P) (S*Q) ∧
      U.directedGap ht hw h v d D E (R*P) (S*Q) ≤
        Fintype.card (I ⊕ (J ⊕ V)) * cloudCost τ h (Fintype.card ι+1) (fun _ => b) := by
  let k := Classical.arbitrary κ
  let e := (Fintype.equivFin ι).symm
  let M t := (T (e t)).map (c (e t)) k
  have he : Raw.cloudSum E D Q M = combination T c * P := by
    rw [combination,Matrix.sum_mul]
    ext r y
    rw [Matrix.sum_apply,← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (T (e i)).contract (c (e i)) k r y
  exact U.gap_map ht hw hd h v d D E M _ (fun _ => hb)
    (fun i => (T (e i)).map_bound (c (e i)) k hb (hc (e i))) P Q hp hq R S hr hs _ he hi

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Scalar combinations of variables of the same type

The matrix of block transfers combines the variables
coordinate by coordinate, with the same scalar coefficients
throughout each block.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {κ K : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype K]
    (X : K → Type) (D : K → κ → Type) [∀ i, Fintype (X i)] [∀ i j, Fintype (D i j)]
    (A : ∀ t, Matrix (X t) (∀ j, D t j) ℂ)
    (μ ν : K → Type) [∀ t, Fintype (μ t)] [∀ t, Fintype (ν t)]

theorem combination_transfer (c : Link μ ν → ℂ) (z : Register X μ → ℂ)
    (t : K) (j : ν t) (x : X t) :
    (combination (transfer X D A μ ν) c).mulVec z ⟨⟨t,j⟩,x⟩ =
      ∑ i : μ t, c ⟨t,(i,j)⟩ * z ⟨⟨t,i⟩,x⟩ := by
  let T := transfer X D A μ ν
  let y : Register X ν := ⟨⟨t,j⟩,x⟩
  let f (l : Link μ ν) := ((T l).row (c l)).mulVec z y
  have he (i : μ t) : f ⟨t,(i,j)⟩ = c ⟨t,(i,j)⟩ * z ⟨⟨t,i⟩,x⟩ :=
    Raw.carry_mulVec_apply (T ⟨t,(i,j)⟩).v (T ⟨t,(i,j)⟩).u _ z x
  have ho (l : Link μ ν) (h : (⟨l.1,l.2.2⟩ : Sigma ν) ≠ ⟨t,j⟩) : f l = 0 := by
    apply Raw.carry_mulVec_off (T l).v (T l).u _ z y
    rintro ⟨w,hw⟩
    exact h (congrArg Sigma.fst hw)
  rw [combination,Matrix.sum_mulVec,Finset.sum_apply]
  change ∑ l, f l = _
  rw [Fintype.sum_sigma,Fintype.sum_eq_single t]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single j,he]
    exact fun k hk => ho _ (fun h => hk (eq_of_heq (Sigma.mk.inj h).2))
  intro u hu
  exact Finset.sum_eq_zero fun a _ => ho _ (fun h => hu (congrArg Sigma.fst h))

end
end ZilberPink.Spectrum.Presentation

/-!
## Combining two lists of typed variables

One catalogue with the two copy sets added pointwise realizes
the tagged pair of their generators. Both the register and
every column alphabet use the same permutation of copy labels.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {κ K : Type}

def splitRegister (X μ ν : K → Type) :
    Register X (fun t => μ t ⊕ ν t) ≃ Register X μ ⊕ Register X ν where
  toFun
    | ⟨⟨t,.inl i⟩,x⟩ => .inl ⟨⟨t,i⟩,x⟩
    | ⟨⟨t,.inr i⟩,x⟩ => .inr ⟨⟨t,i⟩,x⟩
  invFun
    | .inl ⟨⟨t,i⟩,x⟩ => ⟨⟨t,.inl i⟩,x⟩
    | .inr ⟨⟨t,i⟩,x⟩ => ⟨⟨t,.inr i⟩,x⟩
  left_inv := by rintro ⟨⟨_,_|_⟩,_⟩ <;> rfl
  right_inv := by rintro (⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩) <;> rfl

def splitAlphabet (D : K → κ → Type) (μ ν : K → Type) (j : κ) :
    Alphabet D (fun t => μ t ⊕ ν t) j ≃ Alphabet D μ j ⊕ Alphabet D ν j :=
  splitRegister (fun t => D t j) μ ν

private theorem nest {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) (a : α → ℂ) (x : γ) :
    (∑ y, if g y = x then ∑ z, if f z = y then a z else 0 else 0) =
      ∑ z, if g (f z) = x then a z else 0 := by
  have he y : (if g y = x then ∑ z, if f z = y then a z else 0 else 0) =
      ∑ z, if f z = y then (if g y = x then a z else 0) else 0 := by
    by_cases h : g y = x <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

variable [Fintype κ] [DecidableEq κ] [Fintype K]
    (X : K → Type) (D : K → κ → Type) [∀ t j, Fintype (D t j)]
    (A : ∀ t, Matrix (X t) (∀ j, D t j) ℂ)
    (μ ν : K → Type) [∀ t, Fintype (μ t)] [∀ t, Fintype (ν t)]
local notation "L" => fun t => μ t ⊕ ν t

theorem copies_pair (r : Register X L) (y : ∀ j, Alphabet D L j) :
    copies X D A L r y =
      pair (Alphabet D μ) (Alphabet D ν) (copies X D A μ) (copies X D A ν)
        (splitRegister X μ ν r) (fun j => splitAlphabet D μ ν j (y j)) := by
  classical
  let e := Equiv.piCongrRight (splitAlphabet D μ ν)
  rcases r with ⟨⟨t,i|i⟩,x⟩
  all_goals
    simp only [pair,Raw.tagRows,splitRegister,Equiv.coe_fn_mk,Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr,Matrix.zero_apply,ite_self,Finset.sum_const_zero,
      zero_add,add_zero,copies,stackRows]
    rw [nest]
    refine Finset.sum_congr rfl fun z _ => if_congr ?_ rfl rfl
    exact e.injective.eq_iff.symm

variable [∀ t, Fintype (X t)]
local notation "B" => pair (Alphabet D μ) (Alphabet D ν) (copies X D A μ) (copies X D A ν)

theorem copies_pair_relabel :
    (Raw.rows (Alphabet D L) (copies X D A L)).Relabel
      (Raw.rows (fun j => Alphabet D μ j ⊕ Alphabet D ν j) B) := by
  refine ⟨Option.rec (splitRegister X μ ν) (splitAlphabet D μ ν),fun x => ?_⟩
  exact copies_pair X D A μ ν (x none) (fun j => x (some j))

/-- Joint rows and equation rows can use the same relabeling. -/
theorem copies_pair_mul {I : Type} [Fintype I] (R : Matrix I (Register X μ ⊕ Register X ν) ℂ) :
    (Raw.rows (Alphabet D L) (R.submatrix id (splitRegister X μ ν) * copies X D A L)).Relabel
      (Raw.rows (fun j => Alphabet D μ j ⊕ Alphabet D ν j) (R * B)) := by
  refine ⟨Option.rec (Equiv.refl I) (splitAlphabet D μ ν),fun x => ?_⟩
  let y := fun j => x (some j)
  change (∑ r, R (x none) (splitRegister X μ ν r) * copies X D A L r y) =
    ∑ r, R (x none) r * (B) r (fun j => splitAlphabet D μ ν j (y j))
  rw [← (splitRegister X μ ν).sum_comp]
  exact Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (copies_pair X D A μ ν r y)

end
end ZilberPink.Spectrum.Presentation

/-!
## Joins and intersections of systems on labelled variables

Form the linear systems first, over two independent sets of
variables. Assign generators afterwards. The joint volume
and the equation volume agree with those from tagging the
two assigned systems directly.
-/

namespace ZilberPink.Spectrum
open Presentation NumberField Matrix
noncomputable section

namespace Presentation
variable {κ I J V X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem equations_mul (T : Matrix (I ⊕ V) X ℂ) (C : Matrix X Y ℂ) :
    equations (T*C) = equations T * C := rfl

omit [Fintype Y] in
theorem mix_mul (T : Matrix (Source I J V) X ℂ) (C : Matrix X Y ℂ) (z : ℂ) :
    mix z (T*C) = mix z T * C := by
  ext (((i|j)|t)|u) y
  · rfl
  · rfl
  · simp [mix,Matrix.mul_apply,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  rfl

omit [Fintype Y] in
theorem join_mul (T : Matrix (Source I J V) X ℂ) (C : Matrix X Y ℂ) (z : ℂ) :
    joinRows z (T*C) = joinRows z T * C := by
  rw [joinRows,mix_mul,equations_mul,joinRows]

theorem Full.blocks [Fintype I] [Fintype J]
    {R : Matrix I X ℂ} {S : Matrix J Y ℂ} (hr : Full R) (hs : Full S) :
    Full (fromBlocks R 0 0 S) := by
  rw [full_iff_surjective] at hr hs ⊢
  intro a
  obtain ⟨x,hx⟩ := hr (a ∘ Sum.inl)
  obtain ⟨y,hy⟩ := hs (a ∘ Sum.inr)
  refine ⟨Sum.elim x y,?_⟩
  rw [fromBlocks_mulVec]
  simp only [zero_mulVec,zero_add,add_zero]
  ext (i|j)
  · exact congrFun hx i
  exact congrFun hy j

theorem Full.columns [Fintype I] {R : Matrix I X ℂ} (hr : Full R) (e : Y ≃ X) :
    Full (R.submatrix id e) := by
  rw [full_iff_surjective] at hr ⊢
  intro a
  obtain ⟨x,rfl⟩ := hr a
  refine ⟨x ∘ e,funext fun i => ?_⟩
  exact e.sum_comp (fun j => R i j * x j)

theorem pair_mul [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (P : Matrix X (∀ i, D i) ℂ) (Q : Matrix Y (∀ i, E i) ℂ)
    (R : Matrix I X ℂ) (S : Matrix J Y ℂ) :
    fromBlocks R 0 0 S * pair D E P Q = pair D E (R*P) (S*Q) := by
  simp only [pair,Raw.mul_tagRows,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

end Presentation

namespace Adelic.Evaluation
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (s : ℝ)
    {γ : Type} [Fintype γ] (X : γ → Type) (D : γ → κ → Type)
    [∀ t, Fintype (X t)] [∀ t j, Fintype (D t j)]
    (A : ∀ t, Matrix (X t) (∀ j, D t j) ℂ)
    (μ ν : γ → Type) [∀ t, Fintype (μ t)] [∀ t, Fintype (ν t)]
    (R : Matrix (I ⊕ V) (Register X μ) ℂ) (S : Matrix (J ⊕ V) (Register X ν) ℂ)

local notation "P" => copies X D A μ
local notation "Q" => copies X D A ν
local notation "e" => splitRegister X μ ν
local notation "L" => fun t => μ t ⊕ ν t
local notation "T" => fromBlocks R 0 0 S
local notation "U₁" => pair (Alphabet D μ) (Alphabet D ν) (R*P) (S*Q)
local notation "𝒱" => U.presented ht hw h v s

theorem presented_copies (G : Matrix (I ⊕ V) (Register X μ ⊕ Register X ν) ℂ) :
    𝒱 _ (G.submatrix id e * copies X D A L) =
      𝒱 _ (G * pair (Alphabet D μ) (Alphabet D ν) P Q) := by
  unfold presented
  rw [equations_mul,equations_mul]
  exact congrArg₂ (·-·) (U.total_relabel ht hw h v s (copies_pair_mul X D A μ ν G))
    (U.total_relabel ht hw h v s (copies_pair_mul X D A μ ν (equations G)))

theorem presented_join_copies (z : ℂ) :
    𝒱 _ ((joinRows z T).submatrix id e * copies X D A L) = 𝒱 _ (joinRows z U₁) := by
  rw [U.presented_copies,← join_mul,pair_mul]

theorem presented_meet_copies :
    𝒱 _ ((mix (-1) T).submatrix id e * copies X D A L) = 𝒱 _ (mix (-1) U₁) := by
  rw [U.presented_copies,← mix_mul,pair_mul]

end Adelic.Evaluation

end
end ZilberPink.Spectrum
