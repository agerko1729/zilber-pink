import ZilberPink.Spectrum.Products.Multiple

/-!
# Successive application of two systems

Process each column in the first register and then each output
row in the second. Reversing the order processes the rows first.
The completed bases serve only to write the equations. In either
order the selected coordinates have the same meaning as successive
applications of the given systems. See §B5 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Complement
open scoped Kronecker
noncomputable section
variable {γ δ : Type} {X μ : γ → Type} {Y ν : δ → Type}

def unpack (z : Register X μ → ℂ) : Inputs X μ := fun t i x => z ⟨⟨t,i⟩,x⟩

def column (h : Register Y ν) (z : Inputs (paired X Y) (paired μ ν)) : Inputs X μ :=
  fun t i x => z (t,h.1.1) (i,h.1.2) (x,h.2)

def row (h : Register X μ) (z : Inputs (paired X Y) (paired μ ν)) : Inputs Y ν :=
  fun t i x => z (h.1.1,t) (h.1.2,i) (h.2,x)

private def vector (z : Inputs X μ) : Register X μ → ℂ := fun i => z i.1.1 i.1.2 i.2

namespace System
open Classical
variable {V W : Type} [Fintype γ] [Fintype δ] [Fintype V] [Fintype W]
    [∀ a, Fintype (X a)] [∀ b, Fintype (Y b)]
    (A : System X V) (B : System Y W)
local notation "L" => Register X A.μ
local notation "N" => Register Y B.μ
local notation "p" => pairRegister X A.μ Y B.μ
variable (z : Inputs (paired X Y) (paired A.μ B.μ)) (y : V × W → ℂ)

private def mixed (i : L) (j : N) := (A.coords ⊗ₖ B.coords).mulVec (vector z ∘ (p).symm) (i,j)

private theorem act_mixed (k : Complement.Order) :
    (A.multiple B k).act z y ↔
      (∀ i j, (i,j) ∈ constraints A.slots B.slots k → A.mixed B z i j = 0) ∧
      (∀ a b, A.mixed B z (A.slots (.inr a)) (B.slots (.inr b)) = y (a,b)) := by
  have he (i) : (A.multiple B k).rows.mulVec (vector z) i =
      A.mixed B z (retained A.slots B.slots k i).1 (retained A.slots B.slots k i).2 := by
    change (∑ x, (A.coords ⊗ₖ B.coords) _ (p x) * vector z x) =
      ∑ x, (A.coords ⊗ₖ B.coords) _ x * vector z ((p).symm x)
    rw [← (p).sum_comp]
    rfl
  constructor
  · intro h
    exact ⟨fun i j hij => (he (.inl ⟨(i,j),hij⟩)).symm.trans (congrFun h _),
      fun a b => (he (.inr (a,b))).symm.trans (congrFun h _)⟩
  rintro ⟨h,h'⟩
  funext i
  rcases i with ⟨⟨i,j⟩,hij⟩|⟨a,b⟩
  · exact (he _).trans (h i j hij)
  exact (he _).trans (h' a b)

theorem multiple_minimal (k : Complement.Order) :
    (A.multiple B k).Literal (A.multiple B .minimal) 1 := by
  refine ⟨id,uniform_id,fun z y hz => ?_⟩
  obtain ⟨h,h'⟩ := (A.act_mixed B z y k).mp hz
  exact (A.act_mixed B z y .minimal).mpr ⟨fun i j hij => h i j (imposed_min _ _ _ _ k hij),h'⟩

private theorem apply_slot (x : L → ℂ) (i : A.I ⊕ V) :
    A.coords.mulVec x (A.slots i) = A.rows.mulVec x i :=
  congrArg (fun M => M.mulVec x i) A.coords_rows

private theorem mixed_first (i : A.I ⊕ V) (j : N) :
    A.mixed B z (A.slots i) j =
      B.coords.mulVec (fun b => A.rows.mulVec (vector (column b z)) i) j := by
  simp_rw [← A.apply_slot]
  change ∑ x : L × N, A.coords _ x.1 * B.coords j x.2 * vector z ((p).symm x) =
    ∑ b, B.coords j b * ∑ a, A.coords _ a * vector z ((p).symm (a,b))
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem mixed_second (i : B.I ⊕ W) (j : L) :
    A.mixed B z j (B.slots i) =
      A.coords.mulVec (fun a => B.rows.mulVec (vector (row a z)) i) j := by
  simp_rw [← B.apply_slot]
  change ∑ x : L × N, A.coords j x.1 * B.coords _ x.2 * vector z ((p).symm x) =
    ∑ a, A.coords j a * ∑ b, B.coords _ b * vector z ((p).symm (a,b))
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

private theorem sequence (m : L → N → ℂ) (x : N → Inputs X A.μ) (w : V → W → ℂ)
    (hm : ∀ i j, m (A.slots i) j = B.coords.mulVec (fun b => A.rows.mulVec (vector (x b)) i) j) :
    ((∀ i j, (i,j) ∈ constraints A.slots B.slots .first → m i j = 0) ∧
     (∀ a b, m (A.slots (.inr a)) (B.slots (.inr b)) = w a b)) ↔
      ∃ q : V → N → ℂ, (∀ h, A.act (x h) (fun a => q a h)) ∧ ∀ a, B.act (unpack (q a)) (w a) := by
  have hs : (∀ i j, (i,j) ∈ constraints A.slots B.slots .first → m i j = 0) ↔
      (∀ i j, m (A.slots (.inl i)) j = 0) ∧ (∀ a j, m (A.slots (.inr a)) (B.slots (.inl j)) = 0) := by
    simp only [constraints,imposed,Finset.mem_union,Finset.mem_product,Finset.mem_univ,
      select,Finset.mem_map,true_and,and_true]
    constructor
    · intro h
      exact ⟨fun i j => h _ _ (.inl ⟨i,rfl⟩),
        fun a j => h _ _ (.inr ⟨.inr ⟨a,rfl⟩,⟨j,rfl⟩⟩)⟩
    rintro ⟨h,h'⟩ i j (⟨i',rfl⟩ | ⟨(⟨i',rfl⟩ | ⟨a,rfl⟩),⟨j',rfl⟩⟩)
    · exact h i' _
    · exact h i' _
    exact h' a j'
  let r i h := A.rows.mulVec (vector (x h)) i
  have hz (i) : (∀ j, m (A.slots i) j = 0) ↔ ∀ j, r i j = 0 := by
    have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B.coords).mpr
      (isUnit_iff_ne_zero.mpr B.coords_det))
    simpa only [hm,mulVec_zero,funext_iff,Pi.zero_apply] using hi.eq_iff (a:=r i) (b:=0)
  have hr i j : m (A.slots i) (B.slots j) = B.rows.mulVec (r i) j := by
    rw [hm,B.apply_slot]
  rw [hs]
  simp_rw [hz,hr]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨fun a => r (.inr a),fun h => ?_,fun a => ?_⟩
    · funext i
      cases i with
      | inl i => exact h₁ i h
      | inr i => rfl
    funext j
    cases j with
    | inl j => exact h₂ a j
    | inr j => exact h₃ a j
  rintro ⟨q,h₁,h₂⟩
  have he a : r (.inr a) = q a := funext fun h => congrFun (h₁ h) (.inr a)
  simp_rw [he]
  exact ⟨⟨fun i h => congrFun (h₁ h) (.inl i),fun a j => congrFun (h₂ a) (.inl j)⟩,
    fun a b => congrFun (h₂ a) (.inr b)⟩

theorem act_multiple_first :
    (A.multiple B .first).act z y ↔ ∃ q : V → N → ℂ,
      (∀ h, A.act (column h z) (fun a => q a h)) ∧ ∀ a, B.act (unpack (q a)) (fun b => y (a,b)) :=
  (A.act_mixed B z y .first).trans (A.sequence B _ _ _ (A.mixed_first B z))

theorem act_multiple_second :
    (A.multiple B .second).act z y ↔ ∃ q : W → L → ℂ,
      (∀ h, B.act (row h z) (fun b => q b h)) ∧ ∀ b, A.act (unpack (q b)) (fun a => y (a,b)) := by
  rw [A.act_mixed,← B.sequence A (fun j i => A.mixed B z i j)
    (fun i => row i z) (fun b a => y (a,b)) (A.mixed_second B z)]
  simp only [constraints,imposed,Finset.mem_union,Finset.mem_product,Finset.mem_univ,true_and,and_true]
  grind

end System
end
end ZilberPink.Spectrum.Presentation

/-!
## Distributing a join on the register processed last

The first system acts independently on each copy, so its
intermediate readings split according to the tags of the
second system. Only a permutation of copies is needed on
the inputs. See §B5 of OpenAI, *Adelic comparison for tensors
and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.System
noncomputable section
variable {γ δ V W C : Type} [Fintype γ] [Fintype δ] [Fintype V] [Fintype W]
    {X : γ → Type} {Y : δ → Type} [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (A B : System X V) (D : System Y W)

private theorem uniform_reindex (p : ∀ t, B.μ t ≃ A.μ t) :
    Uniform 1 (fun z : Inputs X A.μ => fun t i => z t (p t i)) := by
  classical
  refine ⟨fun l => if l.2.1 = p l.1 l.2.2 then 1 else 0,fun l => ?_,?_⟩
  · dsimp only
    split_ifs <;> simp
  intro z t i x
  change z t (p t i) x = ∑ j, (if j = p t i then 1 else 0) * z t j x
  simp [ite_mul]

private theorem literal_reindex (p : ∀ t, B.μ t ≃ A.μ t)
    (he : ∀ z y, A.act z y ↔ B.act (fun t i => z t (p t i)) y) :
    A.Literal B 1 ∧ B.Literal A 1 := by
  refine ⟨⟨_,uniform_reindex A B p,fun z y => (he z y).mp⟩,
    ⟨_,uniform_reindex B A (fun t => (p t).symm),fun z y hz => (he _ y).mpr ?_⟩⟩
  simpa only [Equiv.symm_apply_apply] using hz

private def stages (e : W × V ≃ C) (z : Register X A.μ → Inputs Y D.μ) (y : C → ℂ) :=
  ∃ q : W → Register X A.μ → ℂ, (∀ h, D.act (z h) (fun w => q w h)) ∧
    ∀ w, A.act (fun t i x => q w ⟨⟨t,i⟩,x⟩) (fun v => y (e (w,v)))

open private act_join_parts from ZilberPink.Spectrum.Presentations.Maps in
private theorem join_stages (e : W × V ≃ C) (z : Register X (A.join B).μ → Inputs Y D.μ)
    (y : C → ℂ) :
    stages (A.join B) D e z y ↔ ∃ p q,
      stages A D e (fun h => z ⟨⟨h.1.1,.inl h.1.2⟩,h.2⟩) p ∧
      stages B D e (fun h => z ⟨⟨h.1.1,.inr h.1.2⟩,h.2⟩) q ∧ p+q = y := by
  constructor
  · rintro ⟨r,hd,he⟩
    choose p q hp hq h using fun w => act_join_parts (he w)
    refine ⟨fun c => p (e.symm c).1 (e.symm c).2,fun c => q (e.symm c).1 (e.symm c).2,
      ⟨fun w a => r w ⟨⟨a.1.1,.inl a.1.2⟩,a.2⟩,fun a => hd _,?_⟩,
      ⟨fun w a => r w ⟨⟨a.1.1,.inr a.1.2⟩,a.2⟩,fun a => hd _,?_⟩,?_⟩
    · simpa only [Equiv.symm_apply_apply,left] using hp
    · simpa only [Equiv.symm_apply_apply,right] using hq
    funext c
    obtain ⟨⟨w,v⟩,rfl⟩ := e.surjective c
    simpa only [Pi.add_apply,Equiv.symm_apply_apply] using congrFun (h w) v
  rintro ⟨p,q,⟨r,hd,ha⟩,⟨s,hd',hb⟩,rfl⟩
  let u w : Inputs X A.μ := fun t i x => r w ⟨⟨t,i⟩,x⟩
  let v w : Inputs X B.μ := fun t i x => s w ⟨⟨t,i⟩,x⟩
  refine ⟨fun w h => both (u w) (v w) h.1.1 h.1.2 h.2,?_,fun w =>
    (act_join A B (u w) (v w) _).mpr ⟨_,_,ha w,hb w,rfl⟩⟩
  rintro ⟨⟨t,i|i⟩,x⟩
  · exact hd ⟨⟨t,i⟩,x⟩
  exact hd' ⟨⟨t,i⟩,x⟩

private theorem act_parts (z : Inputs X (A.join B).μ) (y : V → ℂ) :
    (A.join B).act z y ↔ ∃ p q, A.act (left z) p ∧ B.act (right z) q ∧ p+q = y := by
  conv_lhs => rw [← both_parts z]
  exact act_join A B _ _ y

theorem join_multiple :
    ((A.join B).multiple D .second).Literal ((A.multiple D .second).join (B.multiple D .second)) 1 ∧
      ((A.multiple D .second).join (B.multiple D .second)).Literal ((A.join B).multiple D .second) 1 := by
  refine literal_reindex _ _ (fun t => (Equiv.sumProdDistrib (A.μ t.1) (B.μ t.1) (D.μ t.2)).symm) ?_
  intro z y
  rw [act_parts]
  simp only [act_multiple_second]
  exact join_stages A B D (Equiv.prodComm W V) (fun h => row h z) y

theorem multiple_join (D : System Y W) (A B : System X V) :
    (D.multiple (A.join B) .first).Literal ((D.multiple A .first).join (D.multiple B .first)) 1 ∧
      ((D.multiple A .first).join (D.multiple B .first)).Literal (D.multiple (A.join B) .first) 1 := by
  refine literal_reindex _ _ (fun t => (Equiv.prodSumDistrib (D.μ t.1) (A.μ t.2) (B.μ t.2)).symm) ?_
  intro z y
  rw [act_parts]
  simp only [act_multiple_first]
  exact join_stages A B D (Equiv.refl _) (fun h => column h z) y

open private Literal.act_unscale from ZilberPink.Spectrum.Presentations.Maps in
theorem scale_multiple (r : ℝ) :
    ((A.scale r).multiple D .second).Literal ((A.multiple D .second).scale r) 1 ∧
      ((A.multiple D .second).scale r).Literal ((A.scale r).multiple D .second) 1 := by
  refine literal_reindex _ _ (fun _ => Equiv.refl _) ?_
  intro z y
  simp only [Literal.act_unscale,act_multiple_second]
  rfl

open private Literal.act_unscale from ZilberPink.Spectrum.Presentations.Maps in
theorem multiple_scale (D : System Y W) (A : System X V) (r : ℝ) :
    (D.multiple (A.scale r) .first).Literal ((D.multiple A .first).scale r) 1 ∧
      ((D.multiple A .first).scale r).Literal (D.multiple (A.scale r) .first) 1 := by
  refine literal_reindex _ _ (fun _ => Equiv.refl _) ?_
  intro z y
  simp only [Literal.act_unscale,act_multiple_first]
  rfl

end
end ZilberPink.Spectrum.Presentation.System
