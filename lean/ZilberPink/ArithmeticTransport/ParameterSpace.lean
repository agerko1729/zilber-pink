import ZilberPink.ArithmeticTransport.Compactness
import ZilberPink.ArithmeticTransport.Continuity
import ZilberPink.ArithmeticTransport.Labels
import ZilberPink.FamilyComparison.Comparison
import ZilberPink.FamilyComparison.ConjugatePath

/-!
# The space of labeled covers in one chart

In fixed dimensions the full data form a constructible set. Reading
monodromy is continuous on that set. A convergent sequence of actions
admits a subsequence with convergent data in some fixed dimensions.
-/

namespace ZilberPink.Energy.Characters.Family
open Coordinates Function Filter Set RiemannCover AffineTest
open scoped Topology
open private test_chart_range from ZilberPink.FamilyComparison.ConjugatePath
noncomputable section
variable {T : ModelObj} {q : ℕ} (D : Family T.M.Points q) (j : Fin T.n)
variable {d n m : ℕ}

abbrev Bundle (d n m : ℕ) := Σ b, Moments.Marked (D.X b) d n m
abbrev Keys (T : ModelObj) (d n m : ℕ) := Fin T.n ⊕ Moments.Labels n m (Fin d)

def coordinates (u : D.Bundle d n m) : Keys T d n m → ℂ :=
  Sum.elim (T.M.chart j (T.M.value u.1)) (Sum.elim u.2.a.val (uncurry u.2.row))

def sheet (u : D.Bundle d n m) : D.Markings d := ⟨u.1, u.2.read⟩

variable {D j} (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0)

include hj in
theorem coordinates_injective : Injective (D.coordinates j (d := d) (n := n) (m := m)) := by
  rintro ⟨x, a, U, hi, hs⟩ ⟨y, b, W, hk, ht⟩ he
  have hh : T.M.chart j (T.M.value x) = T.M.chart j (T.M.value y) := congrArg (· ∘ Sum.inl) he
  have hxy : x = y := congrArg T.M.point (ProjectiveModel.eq_of_chart_eq (hj _) (hj _) hh)
  subst y
  have ha : a = b := Subtype.ext (congrArg (· ∘ Sum.inr ∘ Sum.inl) he)
  have hv : U = W := funext fun i => funext fun k => congrFun he (.inr (.inr (i, k)))
  subst b
  subst W
  rfl

private theorem test_injective {I : Type} [Finite I] (f : Fin d → Fin n → I) :
    Test {w : I → ℂ | Injective (fun i => w ∘ f i)} := by
  let U := {ij : Fin d × Fin d // ij.1 ≠ ij.2}
  have h : Test {w : I → ℂ | ∀ u : U, ¬ ∀ k, w (f u.val.1 k) = w (f u.val.2 k)} :=
    Test.forall' fun ij => (Test.forall' fun k => Test.eq (Expression.proj _) (Expression.proj _)).compl
  convert h using 1
  ext w
  exact ⟨fun hi u hu => u.2 (hi (funext hu)), fun h a b hab => Classical.byContradiction
    fun hn => h ⟨(a, b), hn⟩ (congrFun hab)⟩

include L hj in
theorem test_coordinates : Test (range (D.coordinates j (d := d) (n := n) (m := m))) := by
  let A := Moments.labeledData L.sites L.sectionValue d n m (Fin d)
  let C : Set (Keys T d n m → ℂ) :=
    {w | ∃ t, T.M.rep t j ≠ 0 ∧ T.M.chart j t = w ∘ Sum.inl}
  let S : Set (Keys T d n m → ℂ) := {w | Injective (fun i k => w (.inr (.inr (i, k))))}
  have hc : Test C := (test_chart_range T.M j).preimage fun k => Expression.proj (Sum.inl k)
  have hs : Test S := test_injective (I := Keys T d n m) (d := d) (n := n) (fun i k => .inr (.inr (i, k)))
  have ha : Test A := Moments.labeledData_test L.sites _ L.polynomial
  convert (hc.inter hs).inter ha using 1
  ext w
  constructor
  · rintro ⟨⟨x, u⟩, rfl⟩
    refine ⟨⟨⟨_, hj _, rfl⟩, u.inj⟩, ?_⟩
    change u.a.val ∈ Moments.Good d _ ∧ ∀ i, Moments.Satisfies u.a.val _ (u.row i)
    simp only [coordinates, Sum.elim_comp_inl, L.poles, L.marks]
    exact ⟨u.a.property, u.sat⟩
  rintro ⟨⟨⟨x, _, hx⟩, hu⟩, ha⟩
  let z := T.M.point x
  change T.M.chart j (T.M.value z) = _ at hx
  unfold A Moments.labeledData at ha
  simp only [mem_setOf_eq,←hx, L.poles, L.marks] at ha
  refine ⟨⟨z,⟨⟨w ∘ Sum.inr ∘ Sum.inl, ha.1⟩, fun i k => w (.inr (.inr (i, k))), hu, ha.2⟩⟩, ?_⟩
  funext a
  rcases a with i|j|⟨i, k⟩
  · exact congrFun hx i
  · rfl
  · rfl

include hj in
theorem continuous_base {Y : Type} [TopologicalSpace Y] (p : Y → T.M.Points)
    (h : Continuous (fun y => T.M.chart j (T.M.value (p y)))) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun y U hU => ?_
  obtain ⟨W, hW, hh⟩ := ((T.M.eventually_point_iff (T.M.value (p y)) (· ∈ U)).mp hU).in_chart (hj _)
  exact (h.continuousAt.eventually hW).mono fun z hz => hh _ (hj _) hz

end
end ZilberPink.Energy.Characters.Family

/-!
## Labeled equations determine a continuous map to the covering of actions
-/

namespace ZilberPink.Energy.Characters.Family
open Coordinates Function Filter Set RiemannCover AffineTest
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n} {d n m : ℕ}
local notation "v" => (coordinates D j (d := d) (n := n) (m := m))
variable (hj : ∀ t, T.M.rep t j ≠ 0)

include hj

theorem continuous_sheet {Y : Type} [TopologicalSpace Y] (f : Y → D.Bundle d n m)
    (hc : Continuous (v ∘ f)) : Continuous (D.sheet ∘ f) := by
  let p : C(Y, T.M.Points) := ⟨fun y => (f y).1, continuous_base hj _ (continuous_pi fun i =>
    (continuous_apply (.inl i : Keys T d n m)).comp hc)⟩
  let u : ∀ y, Moments.Marked (D.X (p y)) d n m := fun y => (f y).2
  exact D.continuous_read p (fun y => (u y).a) (fun y => (u y).model) (fun y => (u y).label)
    (continuous_pi fun i => (continuous_apply (.inr (.inl i) : Keys T d n m)).comp hc)
    (fun y => (u y).coords)
    (fun i => continuous_pi fun k => (continuous_apply (.inr (.inr (i, k)) : Keys T d n m)).comp hc)

theorem sheet_tendsto {a : ℕ → D.Bundle d n m} {b : D.Bundle d n m}
    (h : Tendsto (v ∘ a) atTop (𝓝 (v b))) : Tendsto (D.sheet ∘ a) atTop (𝓝 (D.sheet b)) := by
  let F : range v → D.Bundle d n m := fun t => t.property.choose
  let k : D.Bundle d n m → range v := fun t => ⟨v t, mem_range_self _⟩
  have he : v ∘ F = Subtype.val := funext fun t => t.property.choose_spec
  have ht : Tendsto (k ∘ a) atTop (𝓝 (k b)) := tendsto_subtype_rng.mpr h
  have hz (t) : F (k t) = t := coordinates_injective hj (congrFun he (k t))
  have hc := continuous_sheet hj F (he.symm ▸ continuous_subtype_val)
  simpa only [comp_def, hz] using (hc.tendsto (k b)).comp ht

theorem joined_sheets {u w : D.Bundle d n m} (h : JoinedIn (range v) (v u) (v w)) :
    Joined (D.sheet u) (D.sheet w) := by
  obtain ⟨p, hp⟩ := h
  choose f hf using hp
  have he : v ∘ f = p := funext hf
  have h₀ : f 0 = u := coordinates_injective hj ((hf 0).trans p.source)
  have h₁ : f 1 = w := coordinates_injective hj ((hf 1).trans p.target)
  exact ⟨⟨⟨D.sheet ∘ f, continuous_sheet hj f (he.symm ▸ p.continuous)⟩,
    congrArg D.sheet h₀, congrArg D.sheet h₁⟩⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Replacing a presentation without changing its labeled action
-/

namespace ZilberPink.RiemannCover.Moments
open Function Set PathCover Coordinates
open Energy.Characters (Plane)
noncomputable section
variable {X : Plane} {d n m : ℕ} (M : Model X.P n) (L : Fin d ≃ M.layer X.w)
    (a : Base d n m X.P) (ha : range M.F.pos = locus a)

def markedOf : Marked X d n m where
  a := a
  row i := M.F.v (L i).val
  inj _ _ h := L.injective (Subtype.ext (M.F.separates _ _ ((L _).property.trans (L _).property.symm) h))
  sat i := by
    have he : M.F.pos (L i).val ∈ locus a := ha ▸ mem_range_self _
    rw [←congrArg Subtype.val (L i).property]
    exact he.2

theorem read_markedOf : (markedOf M L a ha).read = M.read L := by
  let u := markedOf M L a ha
  have h : M.Conjugate 1 u.model := by
    change id '' range M.F.pos = range u.model.F.pos
    rw [image_id, ha, u.coords]
    rfl
  have hh : L.trans (h.layerEquiv (x := X.w) (y := X.w) rfl) = u.label := by
    refine Equiv.ext fun i => Subtype.ext (u.model.F.separates _ _ ?_ ?_)
    · exact (h.layerEquiv (x := X.w) (y := X.w) rfl (L i)).property.trans (u.label i).property.symm
    · exact congrArg Fin.tail (h.pos (L i).val)
  have he : Relabels (1 : baseAut X.w).val X X (M.read L) u.read :=
    ⟨rfl, n, M, u.model, h, L, rfl, by rw [hh];rfl⟩
  obtain ⟨_, A, K, e, hK⟩ := he.fixed
  rw [← e]
  refine funext fun g => funext fun i => K.injective ?_
  have hp := hK g i
  rw [inv_one, map_one] at hp
  change K (u.read g i) = A.turn X.w (Trace.eta _ g) (K i) at hp
  rw [A.turn_eta,←A.read_eq] at hp
  exact hp

end
end ZilberPink.RiemannCover.Moments

/-!
## A field map on a chart acts on its connected labeled covers
-/

namespace ZilberPink.Energy.Characters.Family
open Coordinates Function Filter Set RiemannCover AffineTest
open scoped Topology Classical
noncomputable section
variable {T : ModelObj} {q : ℕ} (D : Family T.M.Points q) (j : Fin T.n) (σ : ℂ ≃+* ℂ)

/-- No continuity of the chart map is required. -/
structure ChartMap where
  act : T.M.Points → T.M.Points
  chart : ∀ x, T.M.chart j (T.M.value (act x)) = σ ∘ T.M.chart j (T.M.value x)
  puncture : ∀ x t, t ∈ (D.X x).P ↔ σ t ∈ (D.X (act x)).P
  mark : ∀ x, σ (D.X x).w.val = (D.X (act x)).w.val

namespace ChartMap
variable {D j σ} (H : D.ChartMap j σ) {d n m : ℕ}

def move (u : D.Bundle d n m) : D.Bundle d n m :=
  ⟨H.act u.1, Moments.transform u.2.a σ (H.puncture u.1), fun i => σ ∘ u.2.row i,
    fun _ _ h => u.2.inj (funext fun k => σ.injective (congrFun h k)), by
      intro i
      rw [← H.mark]
      exact (Moments.transform_satisfies u.2.a σ _ _).mpr (u.2.sat i)⟩

theorem move_coordinates (u : D.Bundle d n m) :
    D.coordinates j (H.move u) = σ ∘ D.coordinates j u := by
  funext i
  rcases i with i|k|⟨a, b⟩
  · exact congrFun (H.chart u.1) i
  · rfl
  · rfl

theorem move_relabels (u : D.Bundle d n m) :
    Relabels σ (D.X u.1) (D.X (H.act u.1)) u.2.read (H.move u).2.read := by
  let v : Moments.Marked (D.X (H.act u.1)) d n m := (H.move u).2
  have he : u.2.model.Conjugate σ v.model := u.2.conjugate v (H.puncture u.1) rfl
  refine ⟨H.mark u.1, n, u.2.model, v.model, he, u.2.label, rfl, ?_⟩
  rw [u.2.label_conjugate v (H.mark u.1) (fun _ => rfl) he]
  rfl

/-- On realizable actions the permutation function is determined uniquely. -/
def relabel (u : D.Markings d) : D.Markings d :=
  ⟨H.act u.proj, if h : D.IsLabeling u then
    (RealizedAt.unique_relabels h (H.puncture u.proj) (H.mark u.proj)).choose else fun _ => id⟩

theorem relabels {u : D.Markings d} (hu : D.IsLabeling u) :
    Relabels σ (D.X u.proj) (D.X (H.act u.proj)) u.label (H.relabel u).label := by
  simp only [relabel, dif_pos hu]
  exact (RealizedAt.unique_relabels hu (H.puncture u.proj) (H.mark u.proj)).choose_spec.1

theorem relabel_sheet (u : D.Bundle d n m) (hu : D.IsLabeling (D.sheet u)) :
    H.relabel (D.sheet u) = D.sheet (H.move u) := by
  have he := RealizedAt.unique_relabels hu (H.puncture u.1) (H.mark u.1)
  exact congrArg (Sheets.Total.mk (H.act u.1)) (he.unique (H.relabels hu) (H.move_relabels u))

end ChartMap
end
end ZilberPink.Energy.Characters.Family

namespace ZilberPink.Energy.Characters.Family
open Function Set Filter Coordinates RiemannCover
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} (D : Family T.M.Points q) {j : Fin T.n}

/-- Over a convergent sequence of connected actions, a subsequence
admits equations with a valid limit that reads the limiting action. -/
theorem compact_labels (hj : ∀ t, T.M.rep t j ≠ 0) {d : ℕ}
    (b : ℕ → D.Markings d) (u : D.Markings d) (hb : ∀ k, D.IsLabeling (b k))
    (h : Tendsto b atTop (𝓝 u)) :
    ∃ (φ : ℕ → ℕ) (n m : ℕ) (a : ℕ → D.Bundle d n m) (v : D.Bundle d n m),
      (∀ k, D.sheet (a k) = b (φ k)) ∧ D.sheet v = u ∧
        Tendsto (D.coordinates j ∘ a) atTop (𝓝 (D.coordinates j v)) := by
  let o k := (b k).proj
  have ho : Tendsto o atTop (𝓝 u.proj) := ((D.sheets _).continuous_proj.tendsto _).comp h
  choose dims M L _ he using hb
  obtain ⟨φ, hφ, n, m, A, F, r, R, hF, hA, hR, hi, hr⟩ := D.compact_presentations ho M L
  let E k := RiemannCover.Model.of (F k)
  let a : ℕ → D.Bundle d n m := fun k =>
    ⟨o (φ k), Moments.markedOf (E k) (L (φ k)) (A k) (hF k)⟩
  let v : D.Bundle d n m := ⟨u.proj,⟨r, R, hi, hr⟩⟩
  have ha (k) : D.sheet (a k) = b (φ k) := by
    refine congrArg (Sheets.Total.mk (o (φ k))) ?_
    exact (Moments.read_markedOf (E k) (L (φ k)) (A k) (hF k)).trans (he _)
  have ht : Tendsto (D.coordinates j ∘ a) atTop (𝓝 (D.coordinates j v)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    rcases i with i|k|⟨i, k⟩
    · exact tendsto_pi_nhds.mp ((T.M.continuousAt_chart (hj _)).tendsto.comp
        (ho.comp hφ.tendsto_atTop)) i
    · exact tendsto_pi_nhds.mp hA k
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) k
  refine ⟨φ, n, m, a, v, ha, ?_, ht⟩
  have hv := sheet_tendsto hj ht
  rw [show D.sheet ∘ a = b ∘ φ from funext ha] at hv
  exact tendsto_nhds_unique hv (h.comp hφ.tendsto_atTop)

end
end ZilberPink.Energy.Characters.Family
