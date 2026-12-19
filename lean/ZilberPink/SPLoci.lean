import ZilberPink.SPModelObj
import ZilberPink.Graph
import ZilberPink.FiberPower
import ZilberPink.Curve

/-!
# Subvarieties of power models as sets of tuples

Different powers have disjoint images, indexed by tuple length.
The order, closures, numerical functions and optima on each power
can therefore be read on sets of tuples.
-/

namespace ZilberPink.Coordinates

open Set Function

namespace ModelObj

variable (M : ModelObj)

instance : T1Space M.X := M.M.t1

theorem point_dim (x : M.X) : sdim (ZilberPink.point x) = 0 := by
  have hm : IsMin (ZilberPink.point x) := by
    intro Z h y hy
    obtain ⟨z, hz⟩ := Z.isIrreducible.nonempty
    have hzx : z = x := h hz
    have hyx : y = x := hy
    rwa [hyx, ← hzx]
  rw [sdim, Order.height_eq_zero.mpr hm]
  rfl

def sets : Subvariety M.X ↪o Set M.X where
  toFun Z := Z
  inj' := SetLike.coe_injective
  map_rel_iff' := Iff.rfl

theorem image_inside (A : Set M.X) : M.sets '' inside A = Graph.loci A := by
  ext S
  exact ⟨fun ⟨Z, hZ, he⟩ => he ▸ ⟨Z.isIrreducible, Z.isClosed, hZ⟩,
    fun h => ⟨⟨S, h.1, h.2.1⟩, h.2.2, rfl⟩⟩

noncomputable def label (a : Subvariety M.X → ℤ) (S : Set M.X) : ℤ :=
  Function.extend M.sets a (fun _ => 0) S

@[simp] theorem label_apply (a : Subvariety M.X → ℤ) (Z : Subvariety M.X) : M.label a (Z : Set M.X) = a Z :=
  M.sets.injective.extend_apply a _ Z

end ModelObj

open FiberPower

/-- Embedded models, one per tuple length. -/
structure PackedModels (D B : Type) where
  base : ℕ → ModelObj
  pack : ∀ i, (base i).X → Points D B
  inj : ∀ i, Injective (pack i)
  length : ∀ i x, (pack i x).2.length = i
  onto : ∀ u, ∃ x, pack u.2.length x = u

namespace PackedModels

variable {D B : Type} (P : PackedModels D B)

def push (i : ℕ) : Subvariety (P.base i).X ↪o Set (Points D B) :=
  OrderEmbedding.ofMapLEIff (fun Z => P.pack i '' (Z : Set (P.base i).X)) fun Z W =>
    show P.pack i '' (Z : Set _) ⊆ P.pack i '' (W : Set _) ↔ _ from image_subset_image_iff (P.inj i)

private def allPush : (Σ i, Subvariety (P.base i).X) → Set (Points D B) :=
  fun z => P.push z.1 z.2

private theorem injective_allPush : Injective P.allPush := by
  rintro ⟨i, Z⟩ ⟨j, W⟩ he
  change P.push i Z = P.push j W at he
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  have h : P.pack i x ∈ P.push j W := he ▸ ⟨x, hx, rfl⟩
  obtain ⟨y, _, hy⟩ := h
  have hji : j = i := by rw [← P.length j y, hy, P.length]
  subst j
  rw [(P.push i).injective he]

noncomputable def label (a : ∀ i, Subvariety (P.base i).X → ℤ) (S : Set (Points D B)) : ℤ :=
  Function.extend P.allPush (fun z => a z.1 z.2) (fun _ => 0) S

@[simp] theorem label_push (a : ∀ i, Subvariety (P.base i).X → ℤ) (i : ℕ) (Z : Subvariety (P.base i).X) :
    P.label a (P.push i Z) = a i Z :=
  P.injective_allPush.extend_apply _ _ ⟨i, Z⟩

def cl (S : Set (Points D B)) : Set (Points D B) :=
  ⋃ i, P.pack i '' closure (P.pack i ⁻¹' S)

theorem extensive (S : Set (Points D B)) : S ⊆ P.cl S := by
  intro u hu
  obtain ⟨x, hx⟩ := P.onto u
  exact mem_iUnion.mpr ⟨_, x, subset_closure (show P.pack _ x ∈ S from hx.symm ▸ hu), hx⟩

theorem cl_image (i : ℕ) (A : Set (P.base i).X) :
    P.cl (P.pack i '' A) = P.pack i '' closure A := by
  have h : P.pack i ⁻¹' (P.pack i '' A) = A := preimage_image_eq _ (P.inj i)
  unfold cl
  apply Subset.antisymm
  · refine iUnion_subset fun j => ?_
    by_cases hj : j = i
    · subst j
      rw [h]
    have hn : P.pack j ⁻¹' (P.pack i '' A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨y, _, he⟩
      exact hj (by rw [← P.length j x, ← he, P.length])
    rw [hn, closure_empty, image_empty]
    exact empty_subset _
  · refine subset_iUnion_of_subset i ?_
    rw [h]

theorem cl_push (i : ℕ) (Z : Subvariety (P.base i).X) : P.cl (P.push i Z) = P.push i Z := by
  exact (P.cl_image i Z).trans (congrArg (image (P.pack i)) Z.isClosed.closure_eq)

end PackedModels
end ZilberPink.Coordinates
