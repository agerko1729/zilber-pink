import ZilberPink.RationalAdvancePath
import ZilberPink.EARank
import ZilberPink.MRSpan
import ZilberPink.HodgeGrading
import ZilberPink.RelativePointFiniteness

/-!
# A projector below the defect of every larger competitor

The point group need not be computed. It suffices to find a rational
Lie space containing the grading whose filtered rank is strictly
below the source defect of every strict enlargement in the input.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Set EndHodge RationalAdvance
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X) (x : B.X)

def Separates (s : ℤ) : Prop :=
  ∀ Z : Subvariety B.X, Z ≤ Y → point x < Z → s < V.data.e Z

def SeparatingBound (N : ℕ) : Prop :=
  ∃ s : ℤ, Cert V x N s ∧ Separates V Y x s

/-- Used only on optimal points, where the admissible set is nonempty. -/
def separationCost : ℕ := sInf {N | SeparatingBound V Y x N}

variable {V Y x}

theorem SeparatingBound.cost {N : ℕ} (h : SeparatingBound V Y x N) :
    separationCost V Y x ≤ N := Nat.sInf_le h

theorem separating_lie (hx : point x ∈ optima V.data.e (inside (Y : Set B.X))) :
    SeparatingBound V Y x (lieDenominator V (point x)) :=
  ⟨V.data.a (point x), cert V (mem_singleton x), fun Z hZ hl => by
    have := hx.2 Z hZ hl
    rwa [Variation.source_defect_point, ← Variation.domain_point] at this⟩

theorem separationCost_spec (hx : point x ∈ optima V.data.e (inside (Y : Set B.X))) :
    SeparatingBound V Y x (separationCost V Y x) :=
  Nat.sInf_mem (show {N | SeparatingBound V Y x N}.Nonempty from ⟨_, separating_lie hx⟩)

variable {w : ℤ} {a : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {F F' : Mat r}

/-- The data of a certificate in a specified frame. -/
structure LieWitness (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (F : Mat r) (N : ℕ) (s : ℤ) where
  L : Submodule ℂ (Mat r)
  P : Projector (form Q) (subspace L)
  rational : RationalSpace L
  closed : GradingLie.Closed L
  contains : grade w a F ∈ L
  rank_le : Filtered.rank (parabolicSpace a F) L ≤ s
  clears : ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ N ∧ FixedSpan.Integral ((b : ℂ) • P.val)

variable {N : ℕ} {s : ℤ}

theorem Cert.witness (h : Cert V x N s) : Nonempty (LieWitness V.weight V.label (V.Q x) (V.H x x) N s) := by
  obtain ⟨L, P, hr, hc, hg, hs, hd⟩ := h
  exact ⟨L, P, hr, hc, hg, hs, hd⟩

/-- An integral change of marking preserves the bound and the rank.
The equality of matrices is needed even when the witness is not canonical. -/
theorem LieWitness.marked (T : LieWitness w a Q F N s) (e : RationalChange r)
    (hi : e.integral) (hb : Polarized w a Q F) (hb' : Polarized w a Q' F')
    (hQ : ∀ u v, pairing Q' (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (hf : ∀ p, e.l.mulVec '' step a F p = step a F' p) :
    ∃ S : LieWitness w a Q' F' N s, S.P.val = e.endChange.act T.P.val := by
  let L := T.L.map (sandwich e.l e.v)
  have he : e.act '' (T.L : Set (Mat r)) = (L : Set (Mat r)) := rfl
  have hr : RationalSpace L := by
    rintro σ _ ⟨X, hx, rfl⟩
    refine ⟨X.map σ, T.rational σ _ hx, ?_⟩
    change e.l * X.map σ * e.v = (e.l * X * e.v).map σ
    rw [Matrix.map_mul, Matrix.map_mul, e.map_l_aut σ, show e.v.map σ = e.v from e.reverse.map_l_aut σ]
  have hc : GradingLie.Closed L := by
    rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
    refine ⟨_, T.closed X hx Y hy, ?_⟩
    rw [map_sub]
    exact congrArg₂ (· - ·) (e.act_mul X Y) (e.act_mul Y X)
  have hg : grade w a F' ∈ L :=
    ⟨_, T.contains, e.act_grade w hb.basis hb'.basis (e.piece_image_of_step hb hb' hf)⟩
  have ht : Filtered.rank (parabolicSpace a F') L = Filtered.rank (parabolicSpace a F) T.L := by
    apply Filtered.rank_map_of_iff
    intro X _
    change e.act X ∈ parabolic a F' ↔ X ∈ parabolic a F
    refine ⟨fun hX => ?_, fun hX => e.maps_parabolic hf hX⟩
    simpa using e.reverse.maps_parabolic (fun p => e.reverse_image (hf p)) hX
  obtain ⟨P, hm, hp⟩ := T.P.exists_marked hi hb.nondegenerate hb'.nondegenerate hQ he
  obtain ⟨b, hb, hn, hP⟩ := T.clears
  exact ⟨⟨L, P, hr, hc, hg, ht.le.trans T.rank_le, b, hb, hn, hp b hP⟩, hm⟩

theorem gap_rank (T : LieWitness V.weight V.label (V.Q x) (V.H x x) N s) :
    Filtered.rank (parabolicSpace V.label (V.H x x)) (V.pointLieSpace x ⊔ T.L) ≤ s := by
  let F := parabolicSpace V.label (V.H x x)
  have hb := (V.polarized x x (V.covers x)).basis
  have h : V.pointLieSpace x ≤ T.L ⊔ F :=
    GradeProjection.le_sup_of_normalizes hb T.contains T.closed
      (GradingLie.normalizes hb T.rational T.closed T.contains)
  have he : (V.pointLieSpace x ⊔ T.L) ⊔ F = T.L ⊔ F :=
    le_antisymm (sup_le (sup_le h le_sup_left) le_sup_right) (sup_le_sup_right le_sup_right _)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (V.pointLieSpace x ⊔ T.L) F
  rw [he] at hr
  have ht := Submodule.finrank_sup_add_finrank_inf_eq T.L F
  apply le_trans _ T.rank_le
  change Filtered.rank F (V.pointLieSpace x ⊔ T.L) ≤ Filtered.rank F T.L
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates.GradingProjector
