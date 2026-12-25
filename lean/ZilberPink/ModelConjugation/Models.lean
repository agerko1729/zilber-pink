import ZilberPink.Geometric.Families
import ZilberPink.PeriodBounds.Forms
import ZilberPink.PeriodBounds.Frame
import ZilberPink.TernaryDescent.Fields

/-!
# Conjugation after fixing finitely many complex coefficients

The action on the base is a Zariski homeomorphism. It induces an order
isomorphism on irreducible closed subsets. For a fixed regular map, the
coefficients of its graph suffice to make the two actions commute.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set HorizontalDimension
noncomputable section

abbrev Fix (σ : ℂ ≃+* ℂ) (S : Finset ℂ) : Prop := ∀ c ∈ S, σ c = c

structure Action (B : ModelObj) (σ : ℂ ≃+* ℂ) where
  e : B.X ≃ₜ B.X
  spec (x : B.X) : ∃ c : ℂ, c ≠ 0 ∧ B.M.rep (e x) = c • (σ ∘ B.M.rep x)

variable {B : ModelObj} {σ : ℂ ≃+* ℂ} {S T : Finset ℂ}

theorem Fix.mono (h : Fix σ T) (hst : S ⊆ T) : Fix σ S :=
  fun c hc => h c (hst hc)

theorem Fix.symm (h : Fix σ S) : Fix σ.symm S :=
  fun c hc => σ.injective ((σ.apply_symm_apply c).trans (h c hc).symm)

namespace Action
variable (A : Action B σ)

theorem field : B.FieldAction σ A.e := by
  intro x
  obtain ⟨c,hc,he⟩ := A.spec x
  exact (B.M.normalizedCoords_conjugate σ hc he).symm

def ofField {e : B.X ≃ₜ B.X} (h : B.FieldAction σ e) : Action B σ := ⟨e,h.rep⟩

def symm : Action B σ.symm := ofField A.field.symm

theorem chart (j : Fin B.n) (x : B.X) :
    B.M.chart j (A.e x) = σ ∘ B.M.chart j x := (A.field.chart j x).symm

theorem rep_ne (j : Fin B.n) (x : B.X) : B.M.rep (A.e x) j ≠ 0 ↔ B.M.rep x j ≠ 0 := by
  obtain ⟨c,hc,he⟩ := A.spec x
  simp [he,hc]

def var : Subvariety B.X ≃o Subvariety B.X := subvarietyAction A.e

theorem mem (Y : Subvariety B.X) (x : B.X) :
    A.e x ∈ (A.var Y : Set B.X) ↔ x ∈ (Y : Set B.X) := A.e.injective.mem_set_image

theorem sdim (Y : Subvariety B.X) : ZilberPink.sdim (A.var Y) = ZilberPink.sdim Y :=
  sdim_subvarietyAction A.e Y

theorem point (x : B.X) : A.var (ZilberPink.point x) = ZilberPink.point (A.e x) :=
  SetLike.coe_injective (show A.e '' {x} = {A.e x} from image_singleton)

end Action

variable (B)

theorem parameters_action : ∃ S : Finset ℂ, ∀ σ, Fix σ S → Nonempty (Action B σ) := by
  obtain ⟨S,hS⟩ := B.parameters_action
  refine ⟨S,fun σ hσ => ?_⟩
  obtain ⟨s,hs⟩ := hS σ hσ
  exact ⟨Action.ofField hs⟩

theorem parameters_closed {D : Set B.X} (hD : IsClosed D) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ A : Action B σ, A.e '' D = D := by
  obtain ⟨S,hS⟩ := B.parameters_closed hD
  exact ⟨S,fun σ hσ A => hS σ hσ A.e A.field⟩

theorem parameters_map (C : ModelObj) {f : B.X → C.X} (hf : B.M.RegularInCharts C.M f) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (D : Action C σ) x,
      f (A.e x) = D.e (f x) := by
  obtain ⟨S,hS⟩ := B.parameters_map C hf
  exact ⟨S,fun σ hσ A D => hS σ hσ A.e D.e A.field D.field⟩

theorem parameters_scalar {f : B.X → ℂ} (hf : Scalar B f) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) x, f (A.e x) = σ (f x) := by
  let C : ModelObj := { X := AffineLine.Space ∅, n := 2, M := AffineLine.model ∅, smooth := AffineLine.smooth ∅ }
  let g : B.X → C.X := fun x => AffineLine.of (f x) (by simp)
  obtain ⟨S,hS⟩ := parameters_map B C (f := g) hf
  obtain ⟨T,hT⟩ := parameters_action C
  refine ⟨S ∪ T,fun σ hσ A x => ?_⟩
  obtain ⟨D⟩ := hT σ (hσ.mono Finset.subset_union_right)
  have hh := congrFun (D.chart (0 : Fin 2) (g x)) (1 : Fin 2)
  rw [← hS σ (hσ.mono Finset.subset_union_left) A D x] at hh
  simpa [C,g,ProjectiveModel.chart] using hh

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Extending conjugation invariance from flag equations

Every irreducible input contains a smooth open piece with a flag
equation. A member meeting the piece is the image closure of a
member there. The rest lie in the finitely many components of the
complement. Noetherian induction gives one set of coefficients for
all members, independently of their equations.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set HorizontalDimension
open private optima_image from ZilberPink.FilteredLie.Actions
noncomputable section

variable {B : ModelObj} {r : ℕ} {α : Type*}

abbrev Invariant (v : Subvariety B.X → α) : Prop :=
  ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) W, v (A.var W) = v W

theorem invariant_of_pieces (v : Subvariety B.X → α)
    (h : ∀ Y : Subvariety B.X, ∃ P : SmoothPiece B Y, Invariant (B := P.B) (v ∘ P.regular.imageClosure)) :
    Invariant (B := B) v := by
  classical
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) := StrictMono.wellFoundedLT
    (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : TopologicalSpace.Closeds B.X))
    (fun _ _ h => h)
  suffices aux : ∀ Y : Subvariety B.X, ∃ S : Finset ℂ, ∀ σ, Fix σ S →
      ∀ (A : Action B σ) W, W ≤ Y → v (A.var W) = v W by
    obtain ⟨S,hS⟩ := aux (whole B.X)
    exact ⟨S,fun σ hσ A W => hS σ hσ A W (le_whole W)⟩
  intro Y
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
    obtain ⟨P,S,hS⟩ := h Y
    obtain ⟨R,hR⟩ := parameters_action P.B
    obtain ⟨T,hT⟩ := parameters_map P.B B P.regular
    let D := (Y : Set B.X) ∩ P.Uᶜ
    have hD : IsClosed D := Y.isClosed.inter P.isOpen.isClosed_compl
    let J := maximalMembers (inside D)
    letI : Fintype J := (finite_maximalMembers_inside hD).fintype
    have hl (j : J) : j.val < Y := by
      have hj : (j.val : Set B.X) ⊆ D := j.property.1
      refine lt_of_le_of_ne (hj.trans inter_subset_left) (fun he => ?_)
      obtain ⟨x,hx,hy⟩ := P.nonempty
      exact (hj (he.ge hy)).2 hx
    choose G hG using fun j : J => ih j.val (hl j)
    refine ⟨S ∪ R ∪ T ∪ Finset.univ.biUnion G,fun σ hσ A W hw => ?_⟩
    by_cases hx : ∃ x : P.B.X, P.val x ∈ (W : Set B.X)
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨Z,rfl,_⟩ := OrbitLoss.lift_on_piece P hw hx
      obtain ⟨C⟩ := hR σ (fun c hc => hσ c (by simp [hc]))
      have hm := hT σ (fun c hc => hσ c (by simp [hc])) C A
      have he : P.regular.imageClosure (C.var Z) = A.var (P.regular.imageClosure Z) :=
        P.regular.imageClosure_action C.e A.e (fun y => (hm y).symm) Z
      rw [← he]
      exact hS σ (fun c hc => hσ c (by simp [hc])) C Z
    have hd : W ∈ inside D := by
      refine fun x hW => ⟨hw hW,fun hu => ?_⟩
      obtain ⟨y,rfl⟩ := P.range_val.ge ⟨hu,hw hW⟩
      exact hx ⟨y,hW⟩
    obtain ⟨Z,hZ,hW⟩ := exists_maximal_inside hD hd
    let j : J := ⟨Z,hZ⟩
    exact hG j σ (fun c hc => hσ c (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hc⟩))) A W hW

theorem invariant_of_patch (F : (C : ModelObj) → Variation C.M r → Subvariety C.X → α)
    (hp : ∀ {C D : ModelObj} (U : Variation C.M r) {f : D.X → C.X} (hf : D.M.RegularInCharts C.M f) W,
      F D (U.pullback hf) W = F C U (hf.imageClosure W))
    (h : ∀ {C : ModelObj} (U : Variation C.M r), FlagEquation C U → Invariant (B := C) (F C U))
    (V : Variation B.M r) : Invariant (B := B) (F B V) := by
  refine invariant_of_pieces _ fun Y => ?_
  obtain ⟨P,⟨L⟩⟩ := exists_flagEquation V Y
  refine ⟨P.piece,?_⟩
  have he : F P.piece.B (V.pullback P.piece.regular) = F B V ∘ P.piece.regular.imageClosure :=
    funext (hp V P.piece.regular)
  rw [← he]
  exact h _ L

theorem monodromy_of_patch
    (h : ∀ {C : ModelObj} {s : ℕ} (U : Variation C.M s), FlagEquation C U →
      Invariant (B := C) U.restrictedMonodromyRank)
    (V : Variation B.M r) : Invariant (B := B) V.restrictedMonodromyRank :=
  invariant_of_patch (fun _ U => U.restrictedMonodromyRank)
    (fun U _ hf W => U.pullback_restrictedMonodromyRank hf W) (fun U L => h U L) V

theorem Invariant.weakDefect {V : Variation B.M r} (h : Invariant (B := B) V.restrictedMonodromyRank) :
    Invariant (B := B) (HorizontalDimension.weakDefect (B := B) V) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun σ hσ A W => congrArg₂ (· - ·) (hS σ hσ A W) (A.sdim W)⟩

theorem Invariant.optima {v : Subvariety B.X → ℤ} (h : Invariant (B := B) v)
    {D : Set B.X} (hD : IsClosed D) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) W,
      A.var W ∈ optima v (inside D) ↔ W ∈ optima v (inside D) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := parameters_closed B hD
  refine ⟨S ∪ T,fun σ hσ A W => ?_⟩
  have he := optima_image A.e D (hS σ (hσ.mono Finset.subset_union_left) A)
  rw [hT σ (hσ.mono Finset.subset_union_right) A] at he
  nth_rw 1 [← he]
  exact A.var.injective.mem_set_image

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Recovering period dimension from contracted subvarieties

Every point of an input belongs to a contracted member of dimension at
least the generic fiber dimension. On a nonempty open set this is also
an upper bound. Thus an action preserving contraction in both directions
preserves the period dimension, even on singular inputs.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} {σ : ℂ ≃+* ℂ}

private theorem period_le (V : Variation B.M r) (A : Action B σ)
    (h : ∀ W, V.data.p W = 0 → V.data.p (A.var W) = 0) (Y : Subvariety B.X) :
    V.data.p (A.var Y) ≤ V.data.p Y := by
  obtain ⟨G,_,⟨y,hy,hyG⟩,hb⟩ := V.exists_relative_open_fiber_bound (A.var Y)
  obtain ⟨x,rfl⟩ := A.e.surjective y
  obtain ⟨T,ht,hx,hp,hd⟩ := V.exists_large_contracted ((A.mem Y x).mp hy)
  have hl := hb (A.var T) (A.var.monotone ht) ⟨A.e x,(A.mem T x).mpr hx,hyG⟩
  rw [A.sdim T,A.sdim Y,h T hp] at hl
  omega

theorem Action.period_of_monodromy (A : Action B σ) (V : Variation B.M r)
    (h : ∀ W, V.restrictedMonodromyRank (A.var W) = V.restrictedMonodromyRank W)
    (Y : Subvariety B.X) : V.data.p (A.var Y) = V.data.p Y := by
  have hz (W : Subvariety B.X) : V.data.p W = 0 ↔ V.restrictedMonodromyRank W = 0 :=
    ⟨V.restricted_rank_zero,fun hw =>
      le_antisymm ((V.restrictedMonodromyRank_bounds W).1.trans_eq hw) (Int.natCast_nonneg _)⟩
  have hp (W : Subvariety B.X) : V.data.p (A.var W) = 0 ↔ V.data.p W = 0 := by rw [hz,hz,h]
  refine le_antisymm (period_le V A (fun W => (hp W).mpr) Y) ?_
  have hsymm (W : Subvariety B.X) (hw : V.data.p W = 0) : V.data.p (A.symm.var W) = 0 :=
    (hp (A.var.symm W)).mp (by rwa [A.var.apply_symm_apply])
  have hl := period_le V A.symm hsymm (A.var Y)
  change V.data.p (A.var.symm (A.var Y)) ≤ V.data.p (A.var Y) at hl
  rwa [A.var.symm_apply_apply] at hl

theorem period_of_monodromy (V : Variation B.M r) (h : Invariant (B := B) V.restrictedMonodromyRank) :
    Invariant (B := B) V.data.p := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun σ hσ A => A.period_of_monodromy V (hS σ hσ A)⟩

end
end ZilberPink.Coordinates.ModelConjugation
