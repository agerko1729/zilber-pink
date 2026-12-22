import ZilberPink.OrbitLoss.Separation
import ZilberPink.BKUJointBlocks

/-!
# Adjoint Hodge levels of direct sums

The two generic Lie projections are surjective, as are the
monodromy Lie projections. Together they detect every element of
the joint Lie algebra. No independence of summands is required.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w k : ℤ} {r s : ℕ} {z : B.X}
local notation "W" => WeightedVariation B.M w

section Pair

variable (V : Variation B.M r) (U : Variation B.M s) (hw : V.weight = U.weight)
local notation "D" => V.directSum U hw
local notation "L" => projLeft r s
local notation "R" => projRight r s

private theorem block_filtration (x : B.X) {X : Mat (r + s)}
    (hX : X ∈ lieSpace ((D).rational_genericGroup B.smooth x)) :
    X ∈ filtrationSpace (D).label ((D).H x x) k ↔
      (L).l X ∈ filtrationSpace V.label (V.H x x) k ∧
      (R).l X ∈ filtrationSpace U.label (U.H x x) k := by
  let A := V.H x x
  let C := U.H x x
  let a := Fin.append V.label U.label
  have hb := JointCentralizer.generic_blocks (B := B) V U hw x X hX
  have he : (block A C)⁻¹ * X * block A C =
      block (A⁻¹ * (L).l X * A) (C⁻¹ * (R).l X * C) := by
    conv_lhs => rw [hb]
    rw [block_inv (V.polarized x x (V.covers x)).basis (U.polarized x x (U.covers x)).basis,
      block_mul, block_mul]
  change (∀ i j, a i + k < a j → ((block A C)⁻¹ * X * block A C) i j = 0) ↔ _
  rw [he]
  constructor
  · intro h
    constructor
    · intro i j
      simpa only [a, Fin.append_left, block_ll] using h (Fin.castAdd s i) (Fin.castAdd s j)
    intro i j
    simpa only [a, Fin.append_right, block_rr] using h (Fin.natAdd r i) (Fin.natAdd r j)
  rintro ⟨h, h'⟩ i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simpa only [a, Fin.append_left, block_ll] using h _ _
  · exact fun _ => block_lr _ _ _ _
  · exact fun _ => block_rl _ _ _ _
  · simpa only [a, Fin.append_right, block_rr] using h' _ _

theorem level_directSum (hv : LevelAtMost (B := B) V k) (hu : LevelAtMost (B := B) U k) :
    LevelAtMost (B := B) (D) k := by
  obtain ⟨x⟩ := (inferInstance : Nonempty B.X)
  apply (level_iff_filtration _ x k).mpr
  intro X hX
  obtain ⟨hl, hr⟩ := V.generic_projections U x hw
  exact (block_filtration V U hw x hX).mpr
    ⟨(level_iff_filtration V x k).mp hv (hl ▸ Submodule.mem_map_of_mem hX),
      (level_iff_filtration U x k).mp hu (hr ▸ Submodule.mem_map_of_mem hX)⟩

theorem monodromy_above_directSum (hv : MonodromyLevelAbove (B := B) V z k)
    (hu : MonodromyLevelAbove (B := B) U z k) : MonodromyLevelAbove (B := B) (D) z k := by
  intro J hr hj hi hf
  let G := lieSpace ((D).rational_genericGroup B.smooth z)
  let M := lieSpace ((D).rational_algebraicMonodromy z)
  have hg : J ≤ G := hj.trans ((D).lie_algebraicMonodromy_le B.smooth z)
  have hmap {t : ℕ} (T : Variation B.M t) (P : MTQuotient (r + s) t)
      (ht : MonodromyLevelAbove (B := B) T z k)
      (hp : G.map P.l = lieSpace (T.rational_genericGroup B.smooth z))
      (hm : M.map P.l = lieSpace (T.rational_algebraicMonodromy z))
      (hb : ∀ X ∈ G, P.Respects X)
      (hF : ∀ X ∈ J, P.l X ∈ filtrationSpace T.label (T.H z z) k) : J.map P.l = ⊥ := by
    apply ht
    · rintro σ _ ⟨X, hx, rfl⟩
      exact ⟨X.map σ, hr σ X hx, P.l_map σ X⟩
    · exact (Submodule.map_mono hj).trans hm.le
    · rw [← hp]
      rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
      exact ⟨_, hi X hx Y hy, by rw [map_sub, P.l_mul (hb X hx), P.l_mul (hb Y (hg hy))]⟩
    rintro _ ⟨X, hx, rfl⟩
    exact hF X hx
  obtain ⟨gl, gr⟩ := V.generic_projections U z hw
  obtain ⟨ml, mr⟩ := V.monodromy_projections U z hw
  have hb := JointCentralizer.generic_blocks (B := B) V U hw z
  have hF (X) (hx : X ∈ J) := (block_filtration V U hw z (hg hx)).mp (hf hx)
  have hl : J.map (L).l = ⊥ := hmap V L hv gl ml (by
    intro X hx
    exact (congrArg ((L).q * ·) (hb X hx)).trans (project_left _ _)) (fun X hx => (hF X hx).1)
  have hr' : J.map (R).l = ⊥ := hmap U R hu gr mr (by
    intro X hx
    exact (congrArg ((R).q * ·) (hb X hx)).trans (project_right _ _)) (fun X hx => (hF X hx).2)
  refine bot_unique fun X hx => ?_
  have h₁ : (L).l X = 0 := hl.le (Submodule.mem_map_of_mem hx)
  have h₂ : (R).l X = 0 := hr'.le (Submodule.mem_map_of_mem hx)
  rw [hb X (hg hx), h₁, h₂, Transvection.block_zero]
  exact Submodule.zero_mem _

end Pair

theorem level_sum (L : List W) (h : ∀ U ∈ L, LevelAtMost (B := B) U.V k) :
    LevelAtMost (B := B) (sum L).V k := by
  induction L with
  | nil => exact fun _ _ _ i => Fin.elim0 i
  | cons U L ih =>
    exact level_directSum U.V (sum L).V (U.weight.trans (sum L).weight.symm)
      (h U (by simp)) (ih fun T ht => h T (List.mem_cons_of_mem _ ht))

theorem MonodromyLevelAbove.sum (L : List W) (h : ∀ U ∈ L, MonodromyLevelAbove (B := B) U.V z k) :
    MonodromyLevelAbove (B := B) (sum L).V z k := by
  induction L with
  | nil => exact fun _ _ _ _ _ => bot_unique fun X _ => Matrix.ext fun i => Fin.elim0 i
  | cons U L ih =>
    exact monodromy_above_directSum U.V (WeightedVariation.sum L).V
      (U.weight.trans (WeightedVariation.sum L).weight.symm)
      (h U (by simp)) (ih fun T ht => h T (List.mem_cons_of_mem _ ht))

theorem MonodromyLevelAbove.of_period_zero {V : Variation B.M r}
    (hp : V.data.p (whole B.X) = 0) : MonodromyLevelAbove (B := B) V z k := by
  have h : lieSpace (V.rational_algebraicMonodromy z) = ⊥ :=
    Submodule.finrank_eq_zero.mp (V.monodromyDimension_zero_of_period_zero z hp)
  exact fun _ _ hj _ _ => bot_unique (hj.trans h.le)

theorem Higher.monodromy_above {U : W} (h : Higher (B := B) z U k) :
    MonodromyLevelAbove (B := B) U.V z k :=
  monodromyAbove_of_simple U.V h.full h.simple h.higher

theorem monodromy_above_sum (L : List W) (h : ∀ U ∈ L, Higher (B := B) z U k) :
    MonodromyLevelAbove (B := B) (sum L).V z k :=
  MonodromyLevelAbove.sum L fun U hu => (h U hu).monodromy_above

variable {A : ModelObj} {V : Variation B.M r} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

/-- An upper bound survives any regular pullback. -/
theorem LevelAtMost.pullback (h : LevelAtMost (B := B) V k) :
    LevelAtMost (B := A) (V.pullback hf) k := fun x X hx =>
  h (f x) X (lieSpace_mono _ _ (V.pullback_genericGroup_le hf x) hx)

/-- A dominant pullback also detects the upper bound. -/
theorem level_pullback_iff (hd : DenseRange f) :
    LevelAtMost (B := A) (V.pullback hf) k ↔ LevelAtMost (B := B) V k := by
  obtain ⟨x⟩ := (inferInstance : Nonempty A.X)
  rw [level_iff_filtration _ x k, level_iff_filtration V (f x) k]
  have he : lieSpace ((V.pullback hf).rational_genericGroup A.smooth x) =
      lieSpace (V.rational_genericGroup B.smooth (f x)) :=
    SetLike.coe_injective (congrArg lie (V.pullback_genericGroup hf B.smooth A.smooth hd x))
  rw [he]
  rfl

end
end ZilberPink.Coordinates.OrbitLoss
