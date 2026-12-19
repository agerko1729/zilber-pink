import ZilberPink.OrbitComponentRegular
import ZilberPink.OrbitPacketsLabels

/-!
# The sheets in the arithmetic component of a designated lift
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns ArithmeticPiece ComplexGerms
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b : ℕ} {E : CoeffField} {C : CoordinateCover π b}

namespace FineSheet
variable (F : N.FineSheet a j R) (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base)

def atCenter (i : F.labels C hb) : C.total := i.val ⟨_,mem_ball_self F.pos⟩

def arithmeticLabels (E : CoeffField) (i : F.labels C hb) : Set (F.labels C hb) :=
  {t | localIdeal E C.total (F.atCenter hb t).val = localIdeal E C.total (F.atCenter hb i).val}

variable [NumberField E] [PreconnectedSpace C.base]

theorem exists_component (h : ArithmeticPiece E C.total) (hr : ∀ y ∈ C.base, ∃ d, RegularAt C.base y d)
    (i : F.labels C hb) :
    ∃ (D : C.Part) (P : PrimeChart.Spec q), D.cover.OverField E P ∧
      Affine.ideal E P = localIdeal E C.total (F.atCenter hb i).val ∧
      ∀ t ∈ F.arithmeticLabels hb E i, ∃ k : F.labels D.cover hb, F.sheets D.cover hb k = F.sheets C hb t := by
  obtain ⟨D,P,h,hp,he⟩ := C.exists_regular_part h hr (F.atCenter hb i)
  refine ⟨D,P,h,hp,fun t ht => ?_⟩
  have hm := (he (F.atCenter hb t)).mpr ht
  exact ⟨D.label t (t:=⟨_,mem_ball_self F.pos⟩) hm,rfl⟩

theorem mem_of_joined (h : ArithmeticPiece E C.total) (hr : ∀ y ∈ C.base, ∃ d, RegularAt C.base y d)
    (i t : F.labels C hb) (hj : Joined (F.atCenter hb i) (F.atCenter hb t)) :
    t ∈ F.arithmeticLabels hb E i := by
  obtain ⟨D,_,_,_,he⟩ := C.exists_regular_part h hr (F.atCenter hb i)
  exact (he _).mp (D.joined ((he _).mpr rfl) hj)

def ComponentSaving (E : CoeffField) (U : Set (Vec (dimension N.s))) (A B : ℝ) (i : F.labels C hb) : Prop :=
  F.DiskSaving E (fun t : F.arithmeticLabels hb E i => F.sheets C hb t.val) π U b A B ⟨i,rfl⟩

theorem componentSaving (h : ArithmeticPiece E C.total) (hr : ∀ y ∈ C.base, ∃ d, RegularAt C.base y d)
    {U : Set (Vec (dimension N.s))} {A B : ℝ} (i : F.labels C hb)
    (hs : ∀ (D : C.Part) (P : PrimeChart.Spec q), D.cover.OverField E P →
      Affine.ideal E P = localIdeal E C.total (F.atCenter hb i).val →
      ∀ k, F.DiskSaving E (F.sheets D.cover hb) π U b A B k) :
    F.ComponentSaving hb E U A B i := by
  obtain ⟨D,P,hD,hp,hl⟩ := F.exists_component hb h hr i
  choose k hk using fun t : F.arithmeticLabels hb E i => hl _ t.2
  have he (t : F.arithmeticLabels hb E i) : F.liftedHits π (F.sheets D.cover hb) (k t) =
      F.liftedHits π (fun t : F.arithmeticLabels hb E i => F.sheets C hb t.val) t := by
    unfold liftedHits
    rw [hk]
  obtain ⟨a,d,L,h₁,h₂,h₃,h₄⟩ := hs D P hD hp (k ⟨i,rfl⟩)
  rw [he] at h₁
  refine ⟨a,d,L,h₁,h₂,h₃,fun J _ hJ t => ?_⟩
  rw [← he]
  exact h₄ J hJ (k t)

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
