import ZilberPink.Spectrum.Blocked
import Mathlib.Logic.Equiv.Sum

/-!
# Local matrices on interleaved words

An ordering specifies the positions of the two summands. The
left subword carries the old matrix and the right subword must
be identical at its input and output.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {n m k : ℕ} {T X Y Z : Type} {K : Type*}

def zipWord (e : Fin m ⊕ Fin k ≃ Fin n) (x : Fin m → X) (z : Fin k → Z) : Fin n → X ⊕ Z :=
  Sum.map x z ∘ e.symm

def wordTag (e : Fin m ⊕ Fin k ≃ Fin n) : Fin n → Bool := fun j => (e.symm j).isLeft

@[simp] theorem zipWord_inl (e : Fin m ⊕ Fin k ≃ Fin n) (x : Fin m → X) (z : Fin k → Z)
    (j : Fin m) : zipWord e x z (e (.inl j)) = .inl (x j) := by simp [zipWord]

@[simp] theorem zipWord_inr (e : Fin m ⊕ Fin k ≃ Fin n) (x : Fin m → X) (z : Fin k → Z)
    (j : Fin k) : zipWord e x z (e (.inr j)) = .inr (z j) := by simp [zipWord]

theorem tag_zipWord (e : Fin m ⊕ Fin k ≃ Fin n) (x : Fin m → X) (z : Fin k → Z) :
    Sum.isLeft ∘ zipWord e x z = wordTag e := by
  funext j
  simp only [zipWord, wordTag, Function.comp_apply]
  cases e.symm j <;> rfl

theorem zipWord_inj {e : Fin m ⊕ Fin k ≃ Fin n} {x y : Fin m → X} {z w : Fin k → Z}
    (h : zipWord e x z = zipWord e y w) : x = y ∧ z = w :=
  ⟨funext fun j => by simpa using congrFun h (e (.inl j)),
    funext fun j => by simpa using congrFun h (e (.inr j))⟩

variable {E : T → Fin m ⊕ Fin k ≃ Fin n}

theorem zipWord_unique (h : Function.Injective (wordTag ∘ E))
    {s t : T} {x y : Fin m → X} {z w : Fin k → Z}
    (he : zipWord (E s) x z = zipWord (E t) y w) : s = t ∧ x = y ∧ z = w := by
  have ht : s = t := h ((tag_zipWord _ _ _).symm.trans (he ▸ tag_zipWord (E t) y w))
  subst t
  exact ⟨rfl, zipWord_inj he⟩

open Classical in
def liftWord [Zero K] (E : T → Fin m ⊕ Fin k ≃ Fin n)
    (L : (Fin m → X) → (Fin m → Y) → K) (x : Fin n → X ⊕ Z) (y : Fin n → Y ⊕ Z) : K :=
  if h : ∃ t a b z, x = zipWord (E t) a z ∧ y = zipWord (E t) b z then
    L h.choose_spec.choose h.choose_spec.choose_spec.choose
  else 0

theorem liftWord_zip [Zero K] (h : Function.Injective (wordTag ∘ E))
    (L : (Fin m → X) → (Fin m → Y) → K) (t : T)
    (a : Fin m → X) (b : Fin m → Y) (z : Fin k → Z) :
    liftWord E L (zipWord (E t) a z) (zipWord (E t) b z) = L a b := by
  have he : ∃ s a' b' z', zipWord (E t) a z = zipWord (E s) a' z' ∧
      zipWord (E t) b z = zipWord (E s) b' z' := ⟨t, a, b, z, rfl, rfl⟩
  rw [liftWord, dif_pos he]
  obtain ⟨_, hx, hy⟩ := he.choose_spec.choose_spec.choose_spec
  exact congrArg₂ L (zipWord_unique h hx).2.1.symm (zipWord_unique h hy).2.1.symm

theorem liftWord_off [Zero K] (L : (Fin m → X) → (Fin m → Y) → K)
    {x : Fin n → X ⊕ Z} {y : Fin n → Y ⊕ Z}
    (h : ¬ ∃ t a b z, x = zipWord (E t) a z ∧ y = zipWord (E t) b z) :
    liftWord E L x y = 0 := dif_neg h

namespace Raw
variable {ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {A B C : Raw ι K}

def zipIndex (e : Fin m ⊕ Fin k ≃ Fin n)
    (a : (A.power m).Index) (z : (C.power k).Index) : ((A.plus C).power n).Index :=
  fun i => zipWord e (a i) (z i)

def liftMaps (E : T → Fin m ⊕ Fin k ≃ Fin n) (C : Raw ι K) (L : Maps A B m) :
    Maps (A.plus C) (B.plus C) n := fun i => liftWord E (L i)

end Raw
end
end ZilberPink.Spectrum

/-!
## Evaluation on interleaved words

Positions must select the same summand on every leg. When they
do, the lifted matrix acts on the left tensor power and leaves
the right entries unchanged.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {n m k : ℕ} {T X Y Z : Type} {K : Type*}

theorem exists_zipWord {e : Fin m ⊕ Fin k ≃ Fin n} {x : Fin n → X ⊕ Z}
    (h : Sum.isLeft ∘ x = wordTag e) : ∃ a z, x = zipWord e a z := by
  have hl (j : Fin m) : ∃ a, x (e (.inl j)) = .inl a := by
    have ht := congrFun h (e (.inl j))
    cases he : x (e (.inl j)) <;> simp [wordTag, he] at ht ⊢
  have hr (j : Fin k) : ∃ z, x (e (.inr j)) = .inr z := by
    have ht := congrFun h (e (.inr j))
    cases he : x (e (.inr j)) <;> simp [wordTag, he] at ht ⊢
  choose a ha using hl
  choose z hz using hr
  refine ⟨a, z, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [ha, hz]

namespace Raw
variable {ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {A B C : Raw ι K}

theorem exists_zipIndex {e : Fin m ⊕ Fin k ≃ Fin n} {x : ((A.plus C).power n).Index}
    (h : ∀ i, Sum.isLeft ∘ x i = wordTag e) : ∃ a z, x = zipIndex e a z := by
  choose a z hz using fun i => exists_zipWord (h i)
  exact ⟨a, z, funext hz⟩

theorem val_off {x : ((A.plus C).power n).Index} {i j : ι}
    (h : Sum.isLeft ∘ x i ≠ Sum.isLeft ∘ x j) : ((A.plus C).power n).val x = 0 := by
  classical
  obtain ⟨l, hl⟩ := not_forall.mp (mt funext h)
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  let z : (A.plus C).Index := fun i => x i l
  change (A.plus C).val z = 0
  change Sum.isLeft (z i) ≠ Sum.isLeft (z j) at hl
  have ha (a : A.Index) : (fun i => Sum.inl (a i)) ≠ z :=
    fun he => hl (by rw [← he]; rfl)
  have hc (c : C.Index) : (fun i => Sum.inr (c i)) ≠ z :=
    fun he => hl (by rw [← he]; rfl)
  simp [plus, ha, hc]

variable [Nonempty ι]

private theorem val_left (a : A.Index) :
    (A.plus C).val (fun i => Sum.inl (a i)) = A.val a := by
  classical
  have hl (b : A.Index) : (fun i => (Sum.inl (b i) : A.site i ⊕ C.site i)) =
      (fun i => Sum.inl (a i)) ↔ b = a := by simp [funext_iff]
  have hr (b : C.Index) : (fun i => Sum.inr (b i)) ≠ (fun i => Sum.inl (a i)) := by
    simp [funext_iff]
  simp [plus, hl, hr]

private theorem val_right (c : C.Index) :
    (A.plus C).val (fun i => Sum.inr (c i)) = C.val c := by
  classical
  have hr (b : C.Index) : (fun i => (Sum.inr (b i) : A.site i ⊕ C.site i)) =
      (fun i => Sum.inr (c i)) ↔ b = c := by simp [funext_iff]
  have hl (b : A.Index) : (fun i => Sum.inl (b i)) ≠ (fun i => Sum.inr (c i)) := by
    simp [funext_iff]
  simp [plus, hl, hr]

theorem val_zip (e : Fin m ⊕ Fin k ≃ Fin n) (a : (A.power m).Index) (z : (C.power k).Index) :
    ((A.plus C).power n).val (zipIndex e a z) = (A.power m).val a * (C.power k).val z := by
  change (∏ j : Fin n, (A.plus C).val (fun i => zipWord e (a i) (z i) j)) = _
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [zipWord_inl, zipWord_inr, val_left, val_right]
  rfl

variable {E : T → Fin m ⊕ Fin k ≃ Fin n}
  (h : Function.Injective (wordTag ∘ E)) (L : Maps A B m)
include h

private theorem term_support {x : ((A.plus C).power n).Index} {y : ((B.plus C).power n).Index}
    (hne : (∏ i, (liftMaps E C L i (x i) (y i) : K)) * ((B.plus C).power n).val y ≠ 0) :
    ∃ t a b z, x = zipIndex (E t) a z ∧ y = zipIndex (E t) b z := by
  classical
  have hi (i : ι) : ∃ t a b z, x i = zipWord (E t) a z ∧ y i = zipWord (E t) b z := by
    by_contra hf
    have hh : liftMaps E C L i (x i) (y i) = 0 := liftWord_off (L i) hf
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [hh]; rfl
  choose t a b z hx hy using hi
  let p := Classical.arbitrary ι
  have he (i) : t i = t p := by
    apply h
    change wordTag (E (t i)) = wordTag (E (t p))
    rw [← tag_zipWord _ (b i) (z i), ← tag_zipWord _ (b p) (z p), ← hy i, ← hy p]
    by_contra hf
    exact hne (by rw [val_off hf, mul_zero])
  exact ⟨t p, a, b, z, funext fun i => by rw [hx i, he i]; rfl,
    funext fun i => by rw [hy i, he i]; rfl⟩

theorem response_off {x : ((A.plus C).power n).Index}
    (hx : ¬ ∃ t a z, x = zipIndex (E t) a z) : response (liftMaps E C L) x = 0 := by
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra he
  obtain ⟨t, a, b, z, ha, _⟩ := term_support h L he
  exact hx ⟨t, a, z, ha⟩

theorem response_zip (t : T) (a : (A.power m).Index) (z : (C.power k).Index) :
    response (liftMaps E C L) (zipIndex (E t) a z) = response L a * (C.power k).val z := by
  classical
  let x := zipIndex (E t) a z
  let g := fun b : (B.power m).Index => zipIndex (E t) b z
  let v := fun y : ((B.plus C).power n).Index =>
    (∏ i, (liftMaps E C L i (x i) (y i) : K)) * ((B.plus C).power n).val y
  have hg : Function.Injective g := fun _ _ he => funext fun i => (zipWord_inj (congrFun he i)).1
  have hs : ∑ y ∈ Finset.univ.image g, v y = ∑ y, v y := by
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    by_contra hv
    obtain ⟨s, a', b, z', ha, hb⟩ := term_support h L hv
    have he (i : ι) : t = s ∧ a i = a' i ∧ z i = z' i :=
      zipWord_unique h (congrFun ha i)
    have ht := (he (Classical.arbitrary ι)).1
    have hz := funext fun i => (he i).2.2
    subst s
    subst z'
    exact hy (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb.symm⟩)
  change ∑ y, v y = _
  rw [← hs, Finset.sum_image hg.injOn, response, eval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hl (i : ι) : liftMaps E C L i (x i) (g b i) = L i (a i) (b i) :=
    liftWord_zip h (L i) t (a i) (b i) (z i)
  simp only [v, hl]
  rw [show ((B.plus C).power n).val (g b) = _ from val_zip (E t) b z, mul_assoc]

end Raw
end
end ZilberPink.Spectrum

/-!
## Left and right labels in blocks of a direct sum

A pattern fixes the number of left labels in each block. The
positions on each side depend only on those counts. The choices
of the actual subsets within the blocks are independent.
-/

namespace ZilberPink.Spectrum
noncomputable section

abbrev Pattern {n : ℕ} (P : Blocks n) := ∀ j, Fin (P.length j + 1)

namespace Pattern
variable {n : ℕ} {P : Blocks n} (p : Pattern P)

def left : ℕ := ∑ j, (p j).val
def right : ℕ := ∑ j, (P.length j - (p j).val)

theorem total : p.left + p.right = n := by
  have h (j) : (p j).val + (P.length j - (p j).val) = P.length j :=
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (p j).isLt)
  unfold left right
  rw [← Finset.sum_add_distrib]
  simp only [h]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr P.pos

abbrev Tag (j : Fin P.q) := {s : Finset (Fin (P.length j)) // s.card = (p j).val}
abbrev Tags := ∀ j, p.Tag j

def leftPos : (Σ j, Fin (p j).val) ≃ Fin p.left :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin]; rfl)

def rightPos : (Σ j, Fin (P.length j - (p j).val)) ≃ Fin p.right :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin]; rfl)

def block (j : Fin P.q) (u : p.Tag j) :
    Fin (p j).val ⊕ Fin (P.length j - (p j).val) ≃ Fin (P.length j) :=
  let a : Fin (p j).val ≃ {x // x ∈ u.val} := Fintype.equivOfCardEq (by simp [u.property])
  let b : Fin (P.length j - (p j).val) ≃ {x // x ∉ u.val} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl]; simp [u.property])
  (a.sumCongr b).trans (Equiv.sumCompl (· ∈ u.val))

def layout (t : p.Tags) : Fin p.left ⊕ Fin p.right ≃ Fin n :=
  (p.leftPos.symm.sumCongr p.rightPos.symm).trans ((Equiv.sigmaSumDistrib _ _).symm.trans
    ((Equiv.sigmaCongrRight (fun j => p.block j (t j))).trans P.pos))

theorem layout_left (t : p.Tags) (j : Fin P.q) (a : Fin (p j).val) :
    p.layout t (.inl (p.leftPos ⟨j, a⟩)) = P.pos ⟨j, p.block j (t j) (.inl a)⟩ := by
  simp [layout, Sigma.map]

theorem layout_right (t : p.Tags) (j : Fin P.q) (a : Fin (P.length j - (p j).val)) :
    p.layout t (.inr (p.rightPos ⟨j, a⟩)) = P.pos ⟨j, p.block j (t j) (.inr a)⟩ := by
  simp [layout, Sigma.map]

theorem block_tag (j : Fin P.q) (u : p.Tag j) (x : Fin (P.length j)) :
    wordTag (p.block j u) x = true ↔ x ∈ u.val := by
  simp only [block, wordTag, Equiv.symm_trans_apply]
  by_cases hx : x ∈ u.val
  · rw [Equiv.sumCompl_symm_apply_of_pos hx]
    exact iff_of_true rfl hx
  rw [Equiv.sumCompl_symm_apply_of_neg hx]
  exact iff_of_false Bool.false_ne_true hx

theorem block_injective (j : Fin P.q) : Function.Injective (wordTag ∘ p.block j) := by
  intro u v he
  refine Subtype.ext (Finset.ext fun x => ?_)
  rw [← p.block_tag j u, ← p.block_tag j v, show wordTag (p.block j u) = wordTag (p.block j v) from he]

theorem layout_tag (t : p.Tags) (j : Fin P.q) (x : Fin (P.length j)) :
    wordTag (p.layout t) (P.pos ⟨j, x⟩) = wordTag (p.block j (t j)) x := by
  obtain ⟨a | b, rfl⟩ := (p.block j (t j)).surjective x
  · rw [← p.layout_left, wordTag, wordTag, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  rw [← p.layout_right, wordTag, wordTag, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem injective : Function.Injective (wordTag ∘ p.layout) := by
  intro t u he
  funext j
  apply p.block_injective
  funext x
  simpa only [Function.comp_apply, layout_tag] using congrFun he (P.pos ⟨j, x⟩)

/-- Every binary word determines its counts and the subset in each block. -/
theorem unique (P : Blocks n) (f : Fin n → Bool) :
    ∃! p : Pattern P, ∃ t : p.Tags, wordTag (p.layout t) = f := by
  let S (j : Fin P.q) := Finset.univ.filter (fun x : Fin (P.length j) => f (P.pos ⟨j, x⟩) = true)
  let a : Pattern P := fun j => ⟨(S j).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (S j))⟩
  let u : a.Tags := fun j => ⟨S j, rfl⟩
  refine ⟨a, ⟨u, ?_⟩, ?_⟩
  · funext k
    obtain ⟨⟨j, x⟩, rfl⟩ := P.pos.surjective k
    rw [layout_tag, Bool.eq_iff_iff, block_tag]
    simp [u, S]
  rintro b ⟨t, ht⟩
  funext j
  apply Fin.ext
  have he : (t j).val = S j := by
    ext x
    rw [← b.block_tag j (t j), ← b.layout_tag t, ht]
    simp [S]
  exact (t j).property.symm.trans (congrArg Finset.card he)

def seeds : List (List (Fin p.left)) :=
  List.ofFn fun j => List.ofFn fun a => p.leftPos ⟨j, a⟩

theorem seed_length {d : ℕ} (h : ∀ j, P.length j ≤ d) : ∀ t ∈ p.seeds, t.length ≤ d := by
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  rw [List.length_ofFn]
  exact (Nat.lt_succ_iff.mp (p j).isLt).trans (h j)

theorem seeds_partition : Partition p.seeds := by
  have hh : p.seeds.flatten.length = p.left := by
    simp only [seeds, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.length_ofFn]
    rfl
  have hs : List.ofFn id ⊆ p.seeds.flatten := by
    intro x _
    obtain ⟨⟨j, a⟩, rfl⟩ := p.leftPos.surjective x
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨a, rfl⟩⟩
  exact ((List.subperm_of_subset (List.nodup_ofFn.mpr Function.injective_id) hs).perm_of_length_le
    (by rw [hh, List.length_ofFn])).symm

end Pattern
end
end ZilberPink.Spectrum
