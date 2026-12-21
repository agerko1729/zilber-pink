import ZilberPink.BKUCrossAxis
import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.RationalPowerTraces

/-!
# Line conditions for the correspondence theorem
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set
noncomputable section

abbrev base (P : Finset ℂ) : ModelObj := ⟨Space P, 2, model P, smooth P⟩

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r)

/-- This includes the condition on rational ideals of the
original algebraic monodromy and measures the orbit dimension
of the moving part. -/
def LargeMoving : Prop :=
  ∃ (x : Space P) (D : V.MonodromySplit (smooth P) x),
    NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)) ∧
      2 ≤ D.moving.variation.data.a (whole (Space P))

theorem largeMoving_of_full (x : Space P)
    (hi : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)))
    (hf : V.FullMonodromyLie (smooth P) x) (hd : 2 ≤ V.data.a (whole (Space P))) : LargeMoving V := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  exact ⟨x, D, hi, (congrFun (hf.moving_orbit D) _).symm ▸ hd⟩

theorem largeMoving_of_simple (x : Space P) [LieAlgebra.IsSimple ℂ (V.monodromyLie x)]
    (hf : V.FullMonodromyLie (smooth P) x) (hd : 2 ≤ V.data.a (whole (Space P))) : LargeMoving V :=
  largeMoving_of_full V x (V.noProperRationalIdeal_of_simple (B := base P) x) hf hd

variable {B : ModelObj} {w : ℤ} (a : Axis B w) (L : List (Axis B w)) {Y Z : Subvariety B.X}

def Axis.varies (Y : Subvariety B.X) : Prop :=
  ∃ x ∈ (Y : Set B.X), ∃ y ∈ (Y : Set B.X), a.f x ≠ a.f y

theorem Axis.varies_iff (Y : Subvariety B.X) :
    a.varies Y ↔ a.regular.imageClosure Y = whole _ := by
  constructor
  · rintro ⟨x, hx, y, hy, hn⟩
    by_contra he
    obtain ⟨u, hu⟩ := eq_point_of_lt_curve (smooth a.P).1 (sdim_whole _).le he
    have hx' : a.f x ∈ (a.regular.imageClosure Y : Set _) := subset_closure ⟨x, hx, rfl⟩
    have hy' : a.f y ∈ (a.regular.imageClosure Y : Set _) := subset_closure ⟨y, hy, rfl⟩
    rw [hu] at hx' hy'
    exact hn ((mem_singleton_iff.mp hx').trans (mem_singleton_iff.mp hy').symm)
  intro he
  by_contra hn
  obtain ⟨x, hx⟩ := Y.isIrreducible.1
  have ht : a.regular.imageClosure Y ≤ ZilberPink.point (a.f x) := by
    apply closure_minimal _ isClosed_singleton
    rintro _ ⟨y, hy, rfl⟩
    exact mem_singleton_iff.mpr (not_ne_iff.mp fun hh => hn ⟨y, hy, x, hx, hh⟩)
  have hd := (sdim_strictMono (smooth a.P).1).monotone ht
  rw [he, sdim_whole, (base a.P).point_dim] at hd
  omega

theorem retains_iff (hle : Z ≤ Y) :
    Retains L Z Y ↔ ∀ a ∈ L, a.varies Y → a.varies Z := by
  constructor
  · intro h a ha hv
    exact (a.varies_iff Z).mpr ((h a ha).trans ((a.varies_iff Y).mp hv))
  intro h a ha
  by_cases he : a.varies Y
  · exact ((a.varies_iff Z).mp (h a ha he)).trans ((a.varies_iff Y).mp he).symm
  have hi : a.regular.imageClosure Z ≤ a.regular.imageClosure Y := closure_mono (image_mono hle)
  obtain ⟨u, hu⟩ := eq_point_of_lt_curve (smooth a.P).1 (sdim_whole _).le (mt (a.varies_iff Y).mpr he)
  rw [hu] at hi ⊢
  obtain ⟨v, hv⟩ := (a.regular.imageClosure Z).isIrreducible.1
  exact hi.antisymm (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hi hv)) ▸ hv))

end
end ZilberPink.Coordinates.LineProduct
