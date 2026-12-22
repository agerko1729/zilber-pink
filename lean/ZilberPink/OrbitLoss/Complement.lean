import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.DriftLieProjection

/-!
# The trace complement of the point Lie algebra

At any point the trace pairing gives a rational orthogonal complement
inside the generic Lie algebra. By the Jacobi identity this complement
and its first brackets span a rational ideal. At a strict specialization
with rationally simple generic Lie algebra the ideal is the whole algebra.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Matrix GradingProjector GradeProjection
noncomputable section
variable {r : ℕ} {G H C : Submodule ℂ (Mat r)}

/-- An orthogonal decomposition for the trace pairing, with a
rational complement stable under the smaller algebra. -/
structure TraceComplement (G H C : Submodule ℂ (Mat r)) : Prop where
  sup_eq : H ⊔ C = G
  disjoint : Disjoint H C
  rational : RationalSpace C
  stable : ∀ X ∈ H, ∀ Y ∈ C, X * Y - Y * X ∈ C
  orthogonal : ∀ X ∈ C, ∀ Y ∈ H, (X * Y).trace = 0
  nondegenerate : ∀ X ∈ C, (∀ Y ∈ C, (X * Y).trace = 0) → X = 0

/-- If `H` and `C` span `G` and `[H, C] ⊆ C`, then `C + [C, C]`
is an ideal. Neither disjointness nor simplicity is required. -/
theorem bracket_ideal (hc : GradingLie.Closed G) (hr : RationalSpace C) (he : H ⊔ C = G)
    (ht : ∀ X ∈ H, ∀ Y ∈ C, X * Y - Y * X ∈ C) :
    ∃ I : Submodule ℂ (Mat r), RationalSpace I ∧ I ≤ G ∧
      (∀ X ∈ G, ∀ Y ∈ I, X * Y - Y * X ∈ I) ∧ C ≤ I ∧
      ∀ W : Submodule ℂ (Mat r), C ≤ W →
        (∀ X ∈ C, ∀ Y ∈ C, X * Y - Y * X ∈ W) → I ≤ W := by
  let S := {Z : Mat r | Z ∈ C ∨ ∃ X ∈ C, ∃ Y ∈ C, X * Y - Y * X = Z}
  let J := Submodule.span ℂ S
  have hj : C ≤ J := fun X hx => Submodule.subset_span (Or.inl hx)
  have hbr (X : Mat r) (hx : X ∈ C) (Y : Mat r) (hy : Y ∈ C) : X * Y - Y * X ∈ J :=
    Submodule.subset_span (Or.inr ⟨X, hx, Y, hy, rfl⟩)
  have hmin (K : Submodule ℂ (Mat r)) (hk : C ≤ K)
      (hbk : ∀ X ∈ C, ∀ Y ∈ C, X * Y - Y * X ∈ K) : J ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ (hx | ⟨X, hx, Y, hy, rfl⟩)
    · exact hk hx
    · exact hbk _ hx _ hy
  have hcg : C ≤ G := le_sup_right.trans he.le
  have hjg : J ≤ G := hmin G hcg (fun _ hx _ hy => hc _ (hcg hx) _ (hcg hy))
  have hjr : RationalSpace J := by
    intro σ X hx
    induction hx using Submodule.span_induction with
    | mem X hx =>
      rcases hx with hx | ⟨U, hu, T, ht, rfl⟩
      · exact hj (hr σ X hx)
      rw [Matrix.map_sub σ (map_sub σ), Matrix.map_mul, Matrix.map_mul]
      exact hbr _ (hr σ U hu) _ (hr σ T ht)
    | zero => simp
    | add X Y _ _ hx hy =>
      rw [Matrix.map_add σ (map_add σ)]
      exact J.add_mem hx hy
    | smul c X _ hx =>
      rw [show (c • X).map σ = σ c • X.map σ from Matrix.ext fun i j => map_mul σ c (X i j)]
      exact J.smul_mem _ hx
  have hnorm (A : Mat r) (ha : A ∈ H) : J ≤ J.comap (bracket A) := by
    refine hmin _ (fun _ hx => hj (ht _ ha _ hx)) ?_
    intro X hx Y hy
    change A * (X * Y - Y * X) - (X * Y - Y * X) * A ∈ J
    rw [show A * (X * Y - Y * X) - (X * Y - Y * X) * A =
      ((A * X - X * A) * Y - Y * (A * X - X * A)) +
      (X * (A * Y - Y * A) - (A * Y - Y * A) * X) by noncomm_ring]
    exact J.add_mem (hbr _ (ht _ ha _ hx) _ hy) (hbr _ hx _ (ht _ ha _ hy))
  have hcomp (A : Mat r) (ha : A ∈ C) : G ≤ J.comap (bracket A) := by
    rw [← he]
    refine sup_le ?_ (fun _ hx => hbr A ha _ hx)
    intro X hx
    change A * X - X * A ∈ J
    rw [← neg_sub]
    exact J.neg_mem (hj (ht _ hx _ ha))
  have hi : ∀ A ∈ G, ∀ T ∈ J, A * T - T * A ∈ J := by
    intro A ha T hz
    obtain ⟨X, hx, Y, hy, rfl⟩ := Submodule.mem_sup.mp (he.ge ha)
    rw [add_mul, mul_add, add_sub_add_comm]
    exact J.add_mem (hnorm X hx hz) (hcomp Y hy (hjg hz))
  exact ⟨J, hjr, hjg, hi, hj, hmin⟩

private def orthogonal (G H : Submodule ℂ (Mat r)) : Submodule ℂ (Mat r) where
  carrier := {X | X ∈ G ∧ ∀ Y ∈ H, (X * Y).trace = 0}
  zero_mem' := by simp
  add_mem' hx hy := ⟨G.add_mem hx.1 hy.1, fun _ ht => by
    rw [add_mul, trace_add, hx.2 _ ht, hy.2 _ ht, add_zero]⟩
  smul_mem' c _ hx := ⟨G.smul_mem c hx.1, fun _ ht => by
    rw [smul_mul_assoc, trace_smul, hx.2 _ ht, smul_zero]⟩

private theorem rational_orthogonal (hg : RationalSpace G) (hh : RationalSpace H) :
    RationalSpace (orthogonal G H) := by
  intro σ X hx
  refine ⟨hg σ X hx.1, fun Y hy => ?_⟩
  rw [← show (Y.map σ.symm).map σ = Y by ext; simp, ← Matrix.map_mul,
    ← AddMonoidHom.map_trace, hx.2 _ (hh σ.symm Y hy), map_zero]

private theorem orthogonal_stable (hg : GradingLie.Closed G) (hh : GradingLie.Closed H)
    (hle : H ≤ G) (X : Mat r) (hx : X ∈ H) (Y : Mat r) (hy : Y ∈ orthogonal G H) :
    X * Y - Y * X ∈ orthogonal G H := by
  refine ⟨hg _ (hle hx) _ hy.1, fun T ht => ?_⟩
  have hz := hy.2 _ (hh _ ht _ hx)
  rw [mul_sub, trace_sub, ← mul_assoc Y T X, trace_mul_comm (Y * T)] at hz
  rwa [sub_mul, trace_sub, mul_assoc, mul_assoc]

private theorem point_nondegenerate {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} (h : Polarized w a Q B)
    (X : Mat r) (hx : X ∈ lieSpace (rational_pointGroup w a B h.basis))
    (hz : ∀ Y ∈ lieSpace (rational_pointGroup w a B h.basis), (X * Y).trace = 0) : X = 0 := by
  let g := rational_pointGroup w a B h.basis
  obtain ⟨P, _⟩ := exists_projector_lie h (GradingLie.rational_lie g) (GradingLie.closed_lie g)
    (grade_mem_lie w a B h.basis)
  refine Matrix.ext_iff_trace_mul_right.mpr fun Y => ?_
  rw [zero_mul, trace_zero, ← projectLie_fixes h P hx, projectLie_selfAdjoint]
  exact hz _ (projectLie_mem h P Y)

variable {B : ModelObj} (V : Variation B.M r) (x : B.X)

/-- The generic algebra in the marking at `x` occurs at a nearby point
in the same marking. Thus its trace form is nondegenerate too. -/
theorem generic_nondegenerate (X : Mat r)
    (hx : X ∈ lieSpace (V.rational_genericGroup B.smooth x))
    (hz : ∀ Y ∈ lieSpace (V.rational_genericGroup B.smooth x), (X * Y).trace = 0) : X = 0 := by
  obtain ⟨_, y, _, hy, he⟩ := V.exists_genericGroup_near B.smooth (V.openPatch _ _ (V.covers x))
  have h := V.polarized x y hy
  have hg : lieSpace (V.rational_genericGroup B.smooth x) =
      lieSpace (rational_pointGroup V.weight V.label (V.H x y) h.basis) :=
    SetLike.coe_injective (congrArg lie he.symm)
  rw [hg] at hx hz
  exact point_nondegenerate h X hx hz

/-- The trace complement exists for any variation, including at
points where the generic and specialized Lie algebras agree. -/
theorem trace_complement :
    ∃ C, TraceComplement (lieSpace (V.rational_genericGroup B.smooth x)) (V.pointLieSpace x) C := by
  let h := V.polarized x x (V.covers x)
  let g := V.rational_genericGroup B.smooth x
  let m := rational_pointGroup V.weight V.label (V.H x x) h.basis
  let G := lieSpace g
  let H := V.pointLieSpace x
  let C := orthogonal G H
  have hi : H ≤ G := lieSpace_mono m g (pointGroup_le _ _ _ g (V.torus_subset_genericGroup x))
  have he : H ⊔ C = G := by
    obtain ⟨P, _⟩ := exists_projector_lie h (GradingLie.rational_lie m) (GradingLie.closed_lie m)
      (grade_mem_lie _ _ _ h.basis)
    refine le_antisymm (sup_le hi (fun _ ht => ht.1)) fun X hx => ?_
    have hm := projectLie_mem h P X
    refine Submodule.mem_sup.mpr ⟨projectLie h P X, hm, X - projectLie h P X, ?_, by abel⟩
    exact ⟨G.sub_mem hx (hi hm), fun _ ht => by
      rw [sub_mul, trace_sub, projectLie_trace h P X ht, sub_self]⟩
  have hd : Disjoint H C := Submodule.disjoint_def.mpr fun X hx ht =>
    point_nondegenerate h X hx ht.2
  have hr := rational_orthogonal (GradingLie.rational_lie g) (GradingLie.rational_lie m)
  have ht := orthogonal_stable (GradingLie.closed_lie g) (GradingLie.closed_lie m) hi
  refine ⟨C, he, hd, hr, ht, fun _ hx => hx.2, ?_⟩
  intro X hx hz
  refine generic_nondegenerate (B := B) V x X hx.1 fun Y hy => ?_
  obtain ⟨A, ha, T, ht, rfl⟩ := Submodule.mem_sup.mp (he.ge hy)
  rw [mul_add, trace_add, hx.2 _ ha, hz _ ht, add_zero]

end
end ZilberPink.Coordinates.OrbitLoss
