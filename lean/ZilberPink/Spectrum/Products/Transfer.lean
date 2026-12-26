import ZilberPink.Spectrum.Products.Kernel

/-!
# The two sectors for complementary rows

The first two sites are the right and left hubs. A basis
of register labels injects into the words on the cloud.
In the first sector a word is decoded at the left hub.
In the other the word is retained and a new copy of the
register is appended. See §B4 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
noncomputable section
variable {κ R L : Type} {D E : κ → Type} {K : Type*}

abbrev Site (κ : Type) := Option (Option κ)
abbrev Slots (R L : Type) (D : κ → Type) : Site κ → Type := Option.rec R (Option.rec L D)
abbrev Index (R L : Type) (D : κ → Type) := ∀ j, Slots R L D j

def pack (r : R) (l : L) (x : ∀ j, D j) : Index R L D :=
  Option.rec r (Option.rec l x)

def grid (R L : Type) (D : κ → Type) : R × L × (∀ j, D j) ≃ Index R L D where
  toFun u := pack u.1 u.2.1 u.2.2
  invFun x := (x none,x (some none),fun j => x (some (some j)))
  left_inv _ := rfl
  right_inv x := by funext j; rcases j with (_|_|j) <;> rfl

instance finiteSlots [Fintype R] [Fintype L] [∀ j, Fintype (D j)] : ∀ j, Fintype (Slots R L D j) :=
  Option.rec (inferInstance : Fintype R) (Option.rec (inferInstance : Fintype L) fun i => inferInstanceAs (Fintype (D i)))

def box [Fintype R] [Fintype L] (D : κ → Type) [∀ j, Fintype (D j)]
    (f : R → L → (∀ j, D j) → K) : Raw (Site κ) K where
  site := Slots R L D
  finite := finiteSlots
  val x := f (x none) (x (some none)) (fun j => x (some (some j)))

def sites (h : κ → ℝ) (a : ℝ) : Site κ → ℂ :=
  Option.rec (a : ℂ) ((Placement.plane h).site (-a))

abbrev Input (D E : κ → Type) (j : κ) := D j ⊕ E j
abbrev Output (D E : κ → Type) (j : κ) := Unit ⊕ (E j × D j)

def first (r : R) (x : ∀ j, D j) : Index R Unit (Input D E) :=
  pack r () (fun j => Sum.inl (x j))

def extra (r : R) (z : ∀ j, E j) : Index R Unit (Input D E) :=
  pack r () (fun j => Sum.inr (z j))

def sent (r : R) (l : L) : Index R L (Output D E) := pack r l (fun _ => Sum.inl ())

def append (r : R) (l : L) (z : ∀ j, E j) (x : ∀ j, D j) : Index R L (Output D E) :=
  pack r l (fun j => Sum.inr (z j,x j))

open Classical in
def transfer [Zero K] [One K] (u : L ↪ ∀ j, D j) (b : K)
    (y : Index R L (Output D E)) (x : Index R Unit (Input D E)) : K :=
  let r := y none
  let l := y (some none)
  if y = sent r l ∧ x = first r (u l) then 1
  else if ∃ z, y = append r l z (u l) ∧ x = extra r z then b else 0

open Classical in
def resource [Fintype L] [∀ j, Fintype (D j)] [Zero K] [One K]
    (u : L ↪ ∀ j, D j) : Raw (Option κ) K :=
  Raw.rows D (fun i x => if x = u i then 1 else 0)

end
end ZilberPink.Spectrum.Complement

/-!
## Contraction on the two sectors

The first sector sends distinct input words to distinct labels.
The second copies each extra word once per label. The sectors
are disjoint on any nonempty cloud, so a scalar of squared
modulus at most the reciprocal label count gives a contraction
on arbitrary arrays. See §B4 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Adelic.Operator
noncomputable section
variable {κ R L : Type} {D E : κ → Type} {K : Type*} [Field K]
    (u : L ↪ ∀ j, D j) (b : K)

theorem transfer_map {K' : Type*} [Field K'] (e : K →+* K')
    (y : Index R L (Output D E)) (x : Index R Unit (Input D E)) :
    e (transfer u b y x) = transfer u (e b) y x := by
  simp only [transfer,apply_ite e,map_one,map_zero]

private theorem pack_inj {r r' : R} {l l' : L} {x x' : ∀ j, D j} :
    pack r l x = pack r' l' x' ↔ r = r' ∧ l = l' ∧ x = x' := by
  simpa only [Prod.mk.injEq] using
    (grid R L D).injective.eq_iff (a:=(r,l,x)) (b:=(r',l',x'))

variable [Nonempty κ]

private theorem sent_ne_append (r r' : R) (l l' : L) (z : ∀ j, E j) (x : ∀ j, D j) :
    sent r l ≠ append r' l' z x :=
  fun h => Sum.inl_ne_inr (congrFun h (some (some (Classical.arbitrary κ))))

variable [Fintype κ] [DecidableEq κ] [Fintype R] [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (f : Index R Unit (Input D E) → K)

theorem transfer_sent (r : R) (l : L) :
    act (transfer u b) f (sent r l) = f (first r (u l)) := by
  classical
  change ∑ x, transfer u b (sent r l) x * f x = _
  simp [transfer,show (sent r l : Index R L (Output D E)) none = r from rfl,
    show (sent r l : Index R L (Output D E)) (some none) = l from rfl,sent_ne_append,ite_mul]

theorem transfer_append (r : R) (l : L) (z : ∀ j, E j) :
    act (transfer u b) f (append r l z (u l)) = b * f (extra r z) := by
  classical
  have he (t : ∀ j, E j) : append r l z (u l) = append r l t (u l) ↔ z = t := by
    simp only [append,pack_inj]
    simp [funext_iff]
  change ∑ x, transfer u b (append r l z (u l)) x * f x = _
  simp [transfer,show append r l z (u l) none = r from rfl,
    show append r l z (u l) (some none) = l from rfl,(sent_ne_append r r l l z (u l)).symm,he,ite_mul]

omit [Nonempty κ] in
theorem transfer_off (y : Index R L (Output D E))
    (hs : y ≠ sent (y none) (y (some none)))
    (ha : ∀ z, y ≠ append (y none) (y (some none)) z (u (y (some none)))) :
    act (transfer u b) f y = 0 := by
  simp [act,transfer,hs,ha]

variable [Fintype L] [NumberField K] [Scaling K]

theorem transfer_bound (v : NumberField.InfinitePlace K)
    (hb : ‖v.embedding b‖^2 * Fintype.card L ≤ 1) :
    Bound (.inl v) (transfer (R:=R) (E:=E) u b) 1 := by
  classical
  intro f
  let P := R × L
  let Q := R × (∀ j, E j)
  let src : P ⊕ Q → Index R Unit (Input D E) :=
    Sum.elim (fun p => first p.1 (u p.2)) (fun q => extra q.1 q.2)
  let dst : P ⊕ (L × Q) → Index R L (Output D E) :=
    Sum.elim (fun p => sent p.1 p.2) (fun q => append q.2.1 q.1 q.2.2 (u q.1))
  have hi : Function.Injective src := by
    rintro (⟨r,l⟩|⟨r,z⟩) (⟨r',l'⟩|⟨r',z'⟩) h <;>
      simp only [src,Sum.elim_inl,Sum.elim_inr,first,extra,pack_inj] at h <;>
      simp [funext_iff] at h
    · rw [h.1,u.injective (funext h.2)]
    rw [h.1,funext h.2]
  have ho : Function.Injective dst := by
    rintro (⟨r,l⟩|⟨l,r,z⟩) (⟨r',l'⟩|⟨l',r',z'⟩) h <;>
      simp only [dst,Sum.elim_inl,Sum.elim_inr,sent,append,pack_inj] at h <;>
      simp [funext_iff] at h
    · rw [h.1,h.2]
    rw [h.1,h.2.1,funext fun j => (h.2.2 j).1]
  let X := fun x => ‖v.embedding (f x)‖^2
  let Y := fun y => ‖v.embedding (act (transfer u b) f y)‖^2
  simp only [one_pow,one_mul]
  change ∑ y, Y y ≤ ∑ x, X x
  calc
    _ = ∑ t, Y (dst t) := by
      rw [← Finset.sum_image ho.injOn]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have hz : act (transfer u b) f y = 0 := by
        apply transfer_off
        · exact fun h => hy (Finset.mem_image.mpr ⟨.inl (y none,y (some none)),Finset.mem_univ _,h.symm⟩)
        exact fun z h => hy (Finset.mem_image.mpr ⟨.inr (y (some none),y none,z),Finset.mem_univ _,h.symm⟩)
      simp [Y,hz]
    _ ≤ ∑ t, X (src t) := by
      simp only [Fintype.sum_sum_type,dst,src,Sum.elim_inl,Sum.elim_inr,Y,X,transfer_sent,transfer_append,
        map_mul,norm_mul,mul_pow]
      apply add_le_add_right
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb
    _ ≤ _ := by
      rw [← Finset.sum_image hi.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end
end ZilberPink.Spectrum.Complement
