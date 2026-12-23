import ZilberPink.OrbitLoss.Fibers
import ZilberPink.BKUCutCurveFiber
import ZilberPink.Slicing.Coordinates

/-!
# Transverse sections detecting every divisor of strict Hodge rank loss

## Hodge rank along a divisor

A divisor with strict orbit rank loss is special. Away from the other
proper special subvarieties its point rank is generic, and every
subvariety through that point leaving the divisor has ambient rank.
-/

namespace ZilberPink.Coordinates.Slicing

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Z T : Subvariety B.X}
local notation "S" => whole B.X

/-- Irreducible closed subvarieties of codimension one in the base. -/
def hypersurfaces (B : ModelObj) : Set (Subvariety B.X) :=
  {Y | sdim Y + 1 = sdim (whole B.X)}

def divisors : Set (Subvariety B.X) :=
  {Y ∈ hypersurfaces B | V.data.a Y < V.data.a S}

/-- Divisors along which at least two Hodge domain dimensions are lost. -/
def lossTwo : Set (Subvariety B.X) :=
  {Z | sdim Z + 1 = sdim S ∧ V.data.a Z + 2 ≤ V.data.a S}

theorem lossTwo_subset : lossTwo (B := B) V ⊆ divisors (B := B) V := by
  rintro Z ⟨hd, ha⟩
  exact ⟨hd, by omega⟩

theorem eq_of_contains (hd : Z ∈ hypersurfaces B) (hle : Z ≤ T) (ht : T < S) : T = Z := by
  rcases hle.eq_or_lt with he | hlt
  · exact he.symm
  have h := sdim_strictMono B.smooth.1 hlt
  have k := sdim_strictMono B.smooth.1 ht
  change sdim Z + 1 = sdim S at hd
  omega

private theorem exists_properSpecial (h : V.data.a Z < V.data.a S) :
    ∃ W ∈ OrbitLoss.properSpecial (B := B) V, Z ≤ W ∧ V.data.a Z = V.data.a W := by
  obtain ⟨W, hs, hw, he⟩ := V.exists_special_above B.smooth.1 Z
  have ha := V.domain_eq_smooth B.smooth hw he.symm
  refine ⟨W, ⟨hs, lt_of_le_of_ne (le_whole W) ?_⟩, hw, ha⟩
  rintro rfl
  exact h.ne ha

theorem special (h : Z ∈ divisors (B := B) V) : Z ∈ OrbitLoss.properSpecial (B := B) V := by
  obtain ⟨W, hs, hw, _⟩ := exists_properSpecial V h.2
  rwa [eq_of_contains h.1 hw hs.2] at hs

theorem countable : (divisors (B := B) V).Countable :=
  (V.countable_special_smooth B.smooth (V.closedTransported B.smooth)).mono
    fun _ h => (special V h).1

/-- A point of the divisor lying on no other proper special subvariety. -/
def AvoidsOthers (Z : Subvariety B.X) (x : B.X) : Prop :=
  x ∈ (Z : Set B.X) ∧ ∀ W ∈ OrbitLoss.properSpecial (B := B) V, x ∈ (W : Set B.X) → W = Z

variable {V} {x : B.X}

theorem AvoidsOthers.rank (hx : AvoidsOthers (B := B) V Z x) (h : Z ∈ divisors (B := B) V) :
    V.pointOrbitRank x = V.data.a Z := by
  rw [← V.domain_point x]
  have hp : V.data.a (point x) < V.data.a S := by
    rw [V.domain_point]
    exact ((V.domain_isGreatest Z).2 ⟨x, hx.1, rfl⟩).trans_lt h.2
  obtain ⟨W, hw, he, ha⟩ := exists_properSpecial V hp
  rwa [hx.2 W hw (he rfl)] at ha

theorem AvoidsOthers.ambient (hx : AvoidsOthers (B := B) V Z x)
    (ht : x ∈ (T : Set B.X)) (hn : ¬ T ≤ Z) : V.data.a T = V.data.a S := by
  obtain ⟨y, _, hy⟩ := (V.domain_isGreatest T).1
  refine le_antisymm ((V.domain_isGreatest S).2 ⟨y, mem_univ y, hy⟩) (le_of_not_gt ?_)
  intro h
  obtain ⟨W, hw, htW, _⟩ := exists_properSpecial V h
  exact hn (hx.2 W hw (htW ht) ▸ htW)

end
end ZilberPink.Coordinates.Slicing

/-!
## Finitely many transverse curves

Fix a chart and a coordinate projection. One complex fiber meets all
divisors transverse to that projection outside every other proper
special subvariety. The choices of chart and projection are finite.
-/

namespace ZilberPink.Coordinates.Slicing

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "S" => whole B.X

/-- A curve component meeting the affine chart in which it was cut. -/
def Cut (B : ModelObj) (T : Subvariety B.X) : Prop :=
  sdim T = 1 ∧ ∃ (m : ℕ) (j : Fin B.n) (q : Fin m → Fin B.n) (a : Vec m),
    T ∈ maximalMembers (inside (CutCurve.fiber B j q a)) ∧
    ∃ x ∈ (T : Set B.X), B.M.rep x j ≠ 0

private def transverse {m : ℕ} (j i : Fin B.n) (q : Fin m → Fin B.n) :=
  {Z ∈ divisors (B := B) V | sdim Z = m ∧ ∃ x ∈ (Z : Set B.X),
    x ∈ B.M.coordinateTest Z j q ∧ x ∈ B.M.coordinateTest univ j (Fin.cons i q)}

private theorem exists_coordinates {m : ℕ} {Z : Subvariety B.X}
    (h : Z ∈ divisors (B := B) V) (hm : sdim Z = m) :
    ∃ (j i : Fin B.n) (q : Fin m → Fin B.n), Z ∈ transverse V j i q := by
  have he : (Order.height Z).toNat = m := by unfold sdim at hm; omega
  subst m
  obtain ⟨j, q, i, x, hx, _, hq, hi, _⟩ := CutCurve.exists_algebraic_projection h.1
    isClosed_empty (not_subset.mpr (Z.isIrreducible.1.imp fun _ hx => ⟨hx, id⟩))
  exact ⟨j, i, q, h, rfl, x, hx, hq, hi⟩

private theorem single_fiber {m : ℕ} (j i : Fin B.n) (q : Fin m → Fin B.n) :
    ∃ F : Set (Subvariety B.X), F.Finite ∧
      (∀ T ∈ F, Cut B T ∧ V.data.a T = V.data.a S) ∧
      ∀ Z ∈ transverse V j i q, ∃ T ∈ F, ∃ x ∈ (T : Set B.X), AvoidsOthers V Z x := by
  let E := transverse V j i q
  let U := B.M.coordinateTest univ j (Fin.cons i q)
  let D := fun Z : Subvariety B.X => insert Uᶜ
    ((fun W : Subvariety B.X => (W : Set B.X)) '' (OrbitLoss.properSpecial (B := B) V \ {Z}))
  have hc : E.Countable := (countable V).mono fun _ h => h.1
  have hD : ∀ Z ∈ E, (D Z).Countable := by
    have h := V.countable_special_smooth B.smooth (V.closedTransported B.smooth)
    exact fun Z _ => ((h.mono fun _ hw => hw.1.1).image _).insert _
  have hn : ∀ Z ∈ E, ∀ A ∈ D Z, IsClosed A ∧ ¬ (Z : Set B.X) ⊆ A := by
    rintro Z ⟨h, _, x, hx, _, hu⟩ A (rfl | ⟨W, ⟨hw, hne⟩, rfl⟩)
    · exact ⟨(B.M.isOpen_coordinateTest _ _ _).isClosed_compl, fun he => he hx hu⟩
    exact ⟨W.isClosed, fun he => hne (eq_of_contains h.1 he hw.2)⟩
  obtain ⟨a, ha⟩ := common_coordinates j q hc (fun _ h => h.2.1)
    (fun _ h => h.2.2.imp fun _ hx => ⟨hx.2.1, hx.1⟩) D hD hn
  letI := B.M.noetherian
  refine ⟨{T ∈ maximalMembers (inside (CutCurve.fiber B j q a)) |
    Cut B T ∧ V.data.a T = V.data.a S},
    (finite_maximalMembers_inside (CutCurve.closed_fiber B j q a)).subset (fun _ h => h.1),
    fun _ h => h.2, ?_⟩
  intro Z h
  obtain ⟨x, hx, hq, he, hn⟩ := ha Z h
  have hu : x ∈ U := by
    by_contra hx'
    exact hn (mem_sUnion.mpr ⟨_, mem_insert _ _, hx'⟩)
  have hv : AvoidsOthers V Z x := by
    refine ⟨hx, fun W hw hxW => ?_⟩
    by_contra hne
    exact hn (mem_sUnion.mpr ⟨_, mem_insert_of_mem _ ⟨W, ⟨hw, hne⟩, rfl⟩, hxW⟩)
  have hd : (m : ℤ) < sdim S := by
    have ht : sdim Z + 1 = sdim S := h.1.1
    rw [h.2.1] at ht
    omega
  obtain ⟨T, hT, hdT, _, hxT, hl⟩ := CutCurve.exists_transverse_component hd hq hu
  rw [he] at hT
  exact ⟨T, ⟨hT, ⟨hdT, m, j, q, a, hT, x, hxT, hq.1⟩, hv.ambient hxT hl⟩, x, hxT, hv⟩

/-- A finite collection of ambient-rank curves carries a distinct
generic-rank point of every divisor of strict Hodge rank loss. -/
theorem exists_sections : ∃ F : Set (Subvariety B.X), F.Finite ∧
    (∀ T ∈ F, Cut B T ∧ V.data.a T = V.data.a S) ∧
    ∃ f : Subvariety B.X → B.X, InjOn f (divisors (B := B) V) ∧
      ∀ Z ∈ divisors (B := B) V, f Z ∈ locus F ∧ AvoidsOthers V Z (f Z) := by
  classical
  let m := (sdim S - 1).toNat
  let I := Fin B.n × Fin B.n × (Fin m → Fin B.n)
  choose F hf hF hw using fun a : I => single_fiber (B := B) V a.1 a.2.1 a.2.2
  refine ⟨⋃ i, F i, finite_iUnion hf, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, hi⟩ := mem_iUnion.mp hT
    exact hF i T hi
  have he : ∀ Z : Subvariety B.X, ∃ x, Z ∈ divisors (B := B) V →
      x ∈ locus (⋃ i, F i) ∧ AvoidsOthers V Z x := by
    intro Z
    by_cases h : Z ∈ divisors (B := B) V
    · have hd : sdim Z + 1 = sdim S := h.1
      have h₀ : 0 ≤ sdim Z := Int.natCast_nonneg _
      obtain ⟨j, i, q, hq⟩ := exists_coordinates V h (m := m) (by unfold m; omega)
      obtain ⟨T, ht, x, hx, ha⟩ := hw (j, i, q) Z hq
      exact ⟨x, fun _ => ⟨mem_iUnion₂.mpr ⟨T, mem_iUnion.mpr ⟨(j, i, q), ht⟩, hx⟩, ha⟩⟩
    obtain ⟨x, _⟩ := Z.isIrreducible.1
    exact ⟨x, fun h' => (h h').elim⟩
  choose f he using he
  exact ⟨f, fun Z hZ T hT h => (he T hT).2.2 Z (special V hZ) (h ▸ (he Z hZ).2.1), he⟩

end
end ZilberPink.Coordinates.Slicing
