import ZilberPink.Order
import Mathlib.Data.Set.Card

/-!
# Optimal loci in the fibers of a family (§8)

This file works with sets of points. `Family` specifies the eligible loci,
relative closure, dimensions and joint orbit dimensions. `Laws` records the
geometric hypotheses. The main theorem derives a uniform bound for the
number of optima of every fiber from finiteness in the power of order
`t + 1` and uniform component bounds for individual projected loci.

The construction of these data for complex varieties, the Hodge-theoretic
increment inequality, existence of generic points and the Bézout bounds
are external inputs. In particular we assume no product formula for
joint orbit dimensions.
-/

namespace ZilberPink.FiberPower

variable {D B : Type*}

/-- Points of all powers share this type. Coordinates are stored in reverse
order, so the head of the list is the most recently added slot. -/
abbrev Points (D B : Type*) := D × List B

def extend (u : Points D B) (x : B) : Points D B := (u.1, x :: u.2)

/-- Append one independent factor to a set of tuples. -/
def step (U : Set (Points D B)) (Z : Set B) : Set (Points D B) :=
  {v | ∃ u ∈ U, ∃ x ∈ Z, extend u x = v}

theorem step_mono {U V : Set (Points D B)} {Z W : Set B} (hu : U ⊆ V) (hz : Z ⊆ W) :
    step U Z ⊆ step V W := by
  rintro _ ⟨u, h, x, h', rfl⟩
  exact ⟨u, hu h, x, hz h', rfl⟩

/-- A product on the fiber over `b`. -/
def box (b : D) : List (Set B) → Set (Points D B)
  | [] => {(b, [])}
  | Z :: l => step (box b l) Z

theorem box_base (b : D) (l : List (Set B)) : ∀ u ∈ box b l, u.1 = b := by
  induction l with
  | nil => rintro u rfl; rfl
  | cons Z l ih => rintro _ ⟨u, h, x, _, rfl⟩; exact ih u h

/-- Coordinate projections always retain the parameter. -/
inductive Projection
  | all | none | keep (p : Projection) | drop (p : Projection)

def Projection.slots : Projection → List B → List B
  | .all, xs => xs
  | .none, _ => []
  | .keep p, x :: xs => x :: p.slots xs
  | .drop p, _ :: xs => p.slots xs
  | _, [] => []

def Projection.run (p : Projection) (u : Points D B) : Points D B :=
  (u.1, p.slots u.2)

theorem image_keep (p : Projection) (U : Set (Points D B)) (Z : Set B) :
    (p.keep.run '' step U Z) = step (p.run '' U) Z := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨u, hu, x, hx, rfl⟩, rfl⟩
    exact ⟨p.run u, ⟨u, hu, rfl⟩, x, hx, rfl⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, x, hx, rfl⟩
    exact ⟨extend u x, ⟨u, hu, x, hx, rfl⟩, rfl⟩

theorem image_drop (p : Projection) (U : Set (Points D B)) {Z : Set B}
    (hz : Z.Nonempty) : (p.drop.run '' step U Z) = p.run '' U := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨u, hu, _, _, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx⟩ := hz
    exact ⟨extend u x, ⟨u, hu, x, hx, rfl⟩, rfl⟩

/-- Each occurrence of a factor receives its own point. -/
abbrev Mark (B : Type*) := Set B × B

def labels (p : List (Mark B)) : List (Set B) := p.map Prod.fst

def point (b : D) (p : List (Mark B)) : Points D B := (b, p.map Prod.snd)

def Marked (p : List (Mark B)) : Prop := ∀ e ∈ p, e.2 ∈ e.1

theorem mark_box (b : D) (l : List (Set B)) (u : Points D B) (hu : u ∈ box b l) :
    ∃ p, labels p = l ∧ Marked p ∧ point b p = u := by
  induction l generalizing u with
  | nil => exact ⟨[], rfl, by simp [Marked], hu.symm⟩
  | cons Z l ih =>
    obtain ⟨v, hv, x, hx, rfl⟩ := hu
    obtain ⟨p, rfl, hp, rfl⟩ := ih v hv
    refine ⟨(Z, x) :: p, rfl, ?_, rfl⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hx
    · exact hp e he

theorem Marked.mem_box {p : List (Mark B)} (hp : Marked p) (b : D) :
    point b p ∈ box b (labels p) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    exact ⟨point b p, ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)),
      e.2, hp e (List.mem_cons_self ..), rfl⟩

theorem sublist_projection (b : D) {p q : List (Mark B)}
    (h : List.Sublist q p) (hp : Marked p) :
    ∃ r : Projection, r.run (point b p) = point b q ∧
      r.run '' box b (labels p) = box b (labels q) := by
  induction h with
  | slnil => exact ⟨.all, rfl, Set.image_singleton ..⟩
  | cons e h ih =>
    obtain ⟨r, he, hi⟩ := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf))
    refine ⟨.drop r, he, ?_⟩
    exact (image_drop r _ ⟨e.2, hp e (List.mem_cons_self ..)⟩).trans hi
  | cons_cons e h ih =>
    obtain ⟨r, he, hi⟩ := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf))
    refine ⟨.keep r, congrArg (fun u => extend u e.2) he, ?_⟩
    exact (image_keep r _ _).trans (congrArg (fun U => step U e.1) hi)


/-- In the application `fiber b` and `power i` are the collections of
nonempty irreducible relatively closed subvarieties of the fiber and of
the power `R_i`. The latter live on the stratum of tuples of length `i`.
Ranks and dimensions are written as integers to allow signed differences. -/
structure Family (D B : Type*) where
  t : ℕ
  fiber : D → Set (Set B)
  power : ℕ → Set (Set (Points D B))
  closure : Set (Points D B) → Set (Points D B)
  a : Set (Points D B) → ℤ
  dim : Set (Points D B) → ℤ
  aB : Set B → ℤ
  dimB : Set B → ℤ

variable (G : Family D B)

namespace Family

def defect (Y : Set (Points D B)) : ℤ := G.a Y - G.dim Y

def fiberDefect (Z : Set B) : ℤ := G.aB Z - G.dimB Z

def project (r : Projection) (Y : Set (Points D B)) : Set (Points D B) :=
  G.closure (r.run '' Y)

def forget := G.project (.drop .all)

/-- Irreducibles of the fiber of `Y` over a given prefix. -/
def sliceLoci (Y : Set (Points D B)) (u : Points D B) : Set (Set B) :=
  {W | W ∈ G.fiber u.1 ∧ step {u} W ⊆ Y}

def components (Y : Set (Points D B)) (u : Points D B) : Set (Set B) :=
  maximalMembers (G.sliceLoci Y u)

/-- The set of projections of the optima of the full power after
forgetting `k` slots, taking relative closure at each projection. -/
def shadows : ℕ → Set (Set (Points D B))
  | 0 => optima G.defect (G.power (G.t + 1))
  | k + 1 => G.forget '' shadows k

/-- The forbidden choices at the step from level `i` to level `i+1`. -/
def forbidden (i : ℕ) (u : Points D B) : Set (Set B) :=
  ⋃ Y ∈ G.shadows (G.t - i), G.components Y u

/-- Forget the last `i` slots to compute the projection to the base. -/
def forgetMany : ℕ → Set (Points D B) → Set (Points D B)
  | 0, Y => Y
  | i + 1, Y => forgetMany i (G.forget Y)

end Family

/-- Geometric input for the fiber power reduction. The orbit increment
inequality applies to arbitrary deletions of slots. It will be applied
both to slices and to projections of one long product of independent
choices. The separate hypothesis on components in the main theorem
encodes the Bézout bound. -/
structure Laws : Prop where
  extensive : ∀ Y, Y ⊆ G.closure Y
  closed : ∀ {i Y}, Y ∈ G.power i → G.closure Y = Y
  forget_mem : ∀ {i Y}, Y ∈ G.power (i + 1) → G.forget Y ∈ G.power i
  base_point : ∀ b : D, {(b, [])} ∈ G.power 0
  point_mem : ∀ {i Y u}, Y ∈ G.power i → u ∈ Y → {u} ∈ G.power i
  nonempty : ∀ {b W}, W ∈ G.fiber b → W.Nonempty
  step_mem : ∀ {i b Y W}, Y ∈ G.power i → (∀ u ∈ Y, u.1 = b) →
    W ∈ G.fiber b → step Y W ∈ G.power (i + 1)
  mono : ∀ {i X Y}, X ∈ G.power i → Y ∈ G.power i → X ⊆ Y → G.a X ≤ G.a Y
  increment : ∀ (r : Projection) {i X Y}, X ∈ G.power i → Y ∈ G.power i → X ⊆ Y →
    G.a X - G.a (G.project r X) ≤ G.a Y - G.a (G.project r Y)
  generic : ∀ {i Y}, Y ∈ G.power i → ∃ u ∈ Y, G.a {u} = G.a Y
  unit : ∀ {Y}, Y ∈ G.power 0 → G.a Y = 0
  single : ∀ {b W}, W ∈ G.fiber b → G.a (box b [W]) = G.aB W
  base_dim : ∀ {Y}, Y ∈ G.power 0 → G.dim Y ≤ (G.t : ℤ)
  point_dim : ∀ b : D, G.dim {(b, [])} = 0
  step_dim : ∀ {i b Y W}, Y ∈ G.power i → (∀ u ∈ Y, u.1 = b) →
    W ∈ G.fiber b → G.dim (step Y W) = G.dim Y + G.dimB W
  full_bound : ∃ c, ∀ Y ∈ G.power (G.t + 1), G.dim Y ≤ c
  full_inc : ∀ X ∈ G.power (G.t + 1), ∀ Y ∈ G.power (G.t + 1),
    X < Y → G.dim X < G.dim Y
  fiber_bound : ∀ b, ∃ c, ∀ Z ∈ G.fiber b, G.dimB Z ≤ c
  fiber_inc : ∀ b, ∀ Z ∈ G.fiber b, ∀ W ∈ G.fiber b, Z < W → G.dimB Z < G.dimB W
  fiber_dim : ∀ {i Y u W}, Y ∈ G.power (i + 1) → W ∈ G.components Y u →
    G.dim Y - G.dim (G.forget Y) ≤ G.dimB W


/-- A marked box realizes the joint orbit dimension at its marked tuple. -/
def Family.Generic (b : D) (p : List (Mark B)) : Prop :=
  (∀ Z ∈ labels p, Z ∈ G.fiber b) ∧ Marked p ∧ G.a {point b p} = G.a (box b (labels p))

variable {G} (H : Laws G)

namespace Laws

include H

theorem box_mem (b : D) (l : List (Set B)) (hl : ∀ Z ∈ l, Z ∈ G.fiber b) :
    box b l ∈ G.power l.length := by
  induction l with
  | nil => exact H.base_point b
  | cons Z l ih =>
    exact H.step_mem (ih (fun W hw => hl W (List.mem_cons_of_mem _ hw)))
      (box_base b l) (hl Z (List.mem_cons_self ..))

theorem generic_box (b : D) (l : List (Set B)) (hl : ∀ Z ∈ l, Z ∈ G.fiber b) :
    ∃ p, labels p = l ∧ G.Generic b p := by
  obtain ⟨u, hu, ha⟩ := H.generic (H.box_mem b l hl)
  obtain ⟨p, rfl, hp, rfl⟩ := mark_box b l u hu
  exact ⟨p, rfl, hl, hp, ha⟩

/-- A generic tuple for the entire box works for every sublist of slots.
For any such projection, the increment inequality forces the projected
point to have at least the rank of the projected box. Monotonicity gives
the opposite inequality. -/
theorem generic_sublist {b : D} {p q : List (Mark B)} (hp : G.Generic b p)
    (hq : List.Sublist q p) : G.Generic b q := by
  obtain ⟨hf, hm, ha⟩ := hp
  have hqf : ∀ Z ∈ labels q, Z ∈ G.fiber b :=
    fun Z h => hf Z ((hq.map Prod.fst).subset h)
  have hqm : Marked q := fun e h => hm e (hq.subset h)
  refine ⟨hqf, hqm, ?_⟩
  obtain ⟨r, hr, he⟩ := sublist_projection b hq hm
  have hpB := H.box_mem b _ hf
  have hqB := H.box_mem b _ hqf
  have hpPt := H.point_mem hpB (hm.mem_box b)
  have hqPt := H.point_mem hqB (hqm.mem_box b)
  have hi := H.increment r hpPt hpB (Set.singleton_subset_iff.mpr (hm.mem_box b))
  rw [Family.project, Family.project, Set.image_singleton, hr, he, H.closed hqPt,
    H.closed hqB, ha] at hi
  have hlo := H.mono hqPt hqB (Set.singleton_subset_iff.mpr (hqm.mem_box b))
  omega

theorem component_above {Y : Set (Points D B)} {u : Points D B} {Z : Set B}
    (hz : Z ∈ G.sliceLoci Y u) : ∃ W ∈ G.components Y u, Z ⊆ W := by
  obtain ⟨c, hc⟩ := H.fiber_bound u.1
  exact exists_maximal_above G.dimB _ c (fun _ h => hc _ h.1)
    (fun _ h _ h' => H.fiber_inc _ _ h.1 _ h'.1) hz

theorem forget_slice {i : ℕ} {u : Points D B} {W : Set B}
    (hu : {u} ∈ G.power i) (hw : W ∈ G.fiber u.1) :
    G.forget (step {u} W) = {u} := by
  rw [Family.forget, Family.project, image_drop _ _ (H.nonempty hw), Set.image_singleton]
  exact H.closed hu

theorem keep_last_slice {u : Points D B} {W : Set B} (hw : W ∈ G.fiber u.1) :
    G.project (.keep .none) (step {u} W) = box u.1 [W] := by
  rw [Family.project, image_keep, Set.image_singleton]
  exact H.closed (H.box_mem u.1 [W] (by simpa using hw))

theorem subset_forget {U Y : Set (Points D B)} {W : Set B}
    (hw : W.Nonempty) (h : step U W ⊆ Y) : U ⊆ G.forget Y := by
  obtain ⟨x, hx⟩ := hw
  intro u hu
  exact H.extensive _ ⟨extend u x, h ⟨u, hu, x, hx, rfl⟩, rfl⟩

theorem shadows_mem {k i : ℕ} (hk : i + k = G.t + 1) :
    G.shadows k ⊆ G.power i := by
  induction k generalizing i with
  | zero =>
    have hi : i = G.t + 1 := by omega
    subst i
    exact fun _ h => h.1
  | succ k ih =>
    rintro _ ⟨Y, hY, rfl⟩
    exact H.forget_mem (ih (i := i + 1) (by omega) hY)

theorem forgetMany_mem {i : ℕ} {Y : Set (Points D B)} (hY : Y ∈ G.power i) :
    G.forgetMany i Y ∈ G.power 0 := by
  induction i generalizing Y with
  | zero => exact hY
  | succ i ih => exact ih (H.forget_mem hY)

end Laws


/-- At one step the growth of the single-factor orbit from `Z` to `W`
is bounded by the difference of the two *joint* orbit increments. The
first comparison forgets the last factor. The second retains only that
factor and the parameter. Genericity is needed on both consecutive boxes. -/
theorem Laws.joint_increment {i : ℕ} {P Y : Set (Points D B)} {Z W : Set B}
    {u : Points D B} {x : B} (H : Laws G)
    (hp : P ∈ G.power i) (hb : ∀ v ∈ P, v.1 = u.1) (hy : Y ∈ G.power (i + 1))
    (hu : u ∈ P) (hx : x ∈ Z) (hz : Z ∈ G.fiber u.1) (hw : W ∈ G.sliceLoci Y u)
    (hzw : Z ⊆ W) (h₀ : G.a {u} = G.a P) (h₁ : G.a {extend u x} = G.a (step P Z)) :
    G.aB W - G.aB Z ≤ (G.a Y - G.a (G.forget Y)) - (G.a (step P Z) - G.a P) := by
  have hpt := H.point_mem hp hu
  have hbase : ∀ v ∈ ({u} : Set (Points D B)), v.1 = u.1 := by simp
  have hz' := H.step_mem hpt hbase hz
  have hw' := H.step_mem hpt hbase hw.1
  have hstep := H.step_mem hp hb hz
  have hv : extend u x ∈ step {u} Z := ⟨u, rfl, x, hx, rfl⟩
  have haZ : G.a (step {u} Z) = G.a (step P Z) := by
    apply le_antisymm
    · exact H.mono hz' hstep (step_mono (Set.singleton_subset_iff.mpr hu) le_rfl)
    · rw [← h₁]
      exact H.mono (H.point_mem hz' hv) hz' (Set.singleton_subset_iff.mpr hv)
  have hdrop := H.increment (.drop .all) hw' hy hw.2
  change G.a (step {u} W) - G.a (G.forget (step {u} W)) ≤
    G.a Y - G.a (G.forget Y) at hdrop
  rw [H.forget_slice hpt hw.1, h₀] at hdrop
  have hkeep := H.increment (.keep .none) hz' hw' (step_mono le_rfl hzw)
  rw [H.keep_last_slice hz, H.keep_last_slice hw.1, H.single hz, H.single hw.1,
    haZ] at hkeep
  omega

/-- Strict optimality, integral defect and the fiber dimension inequality
force a gain of at least one at each step. -/
theorem Laws.defect_step {i : ℕ} {P Y : Set (Points D B)} {Z W : Set B}
    {u : Points D B} {x : B} (H : Laws G)
    (hp : P ∈ G.power i) (hb : ∀ v ∈ P, v.1 = u.1) (hy : Y ∈ G.power (i + 1))
    (hu : u ∈ P) (hx : x ∈ Z) (hz : Z ∈ optima G.fiberDefect (G.fiber u.1))
    (hw : W ∈ G.components Y u) (hzw : Z < W) (h₀ : G.a {u} = G.a P)
    (h₁ : G.a {extend u x} = G.a (step P Z)) :
    G.defect (G.forget Y) - G.defect P + 1 ≤ G.defect Y - G.defect (step P Z) := by
  have ha := H.joint_increment hp hb hy hu hx hz.1 hw.1 hzw.le h₀ h₁
  have hd := hz.2 W hw.1.1 hzw
  unfold Family.fiberDefect at hd
  have hf := H.fiber_dim hy hw
  unfold Family.defect
  rw [H.step_dim hp hb hz.1]
  omega


/-- The choices, in reverse order. At each step the chosen optimum avoids
the components over the particular marked prefix already constructed. -/
def Family.Avoids (G : Family D B) (b : D) : List (Mark B) → Prop
  | [] => True
  | e :: p => G.Avoids b p ∧ e.1 ∈ optima G.fiberDefect (G.fiber b) ∧
      e.1 ∉ G.forbidden p.length (point b p)

/-- Repeat the same finite list of candidate factors in independent slots. -/
def copies {α : Type*} (l : List α) : ℕ → List α
  | 0 => []
  | n + 1 => l ++ copies l n

theorem copies_subset {α : Type*} (l : List α) (n : ℕ) : copies l n ⊆ l := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact h
    · exact ih h

/-- The pigeonhole step works against the entire projected list at once,
before a particular containing optimum of the full power is selected. -/
theorem select_avoiding {b : D} {h : ℕ}
    (hb : ∀ i ≤ G.t, ∀ u, (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ h)
    (F : Set (Set B)) (hF : F ⊆ optima G.fiberDefect (G.fiber b)) (hlarge : h < F.ncard)
    (l : List (Set B)) (hl : ∀ Z ∈ F, Z ∈ l) {n : ℕ} (hn : n ≤ G.t + 1)
    {p : List (Mark B)} (hp : labels p = copies l n) :
    ∃ q, List.Sublist q p ∧ q.length = n ∧ G.Avoids b q := by
  induction n generalizing p with
  | zero => exact ⟨[], List.nil_sublist _, rfl, trivial⟩
  | succ n ih =>
    change p.map Prod.fst = l ++ copies l n at hp
    obtain ⟨s, p', rfl, hs, hp'⟩ := List.map_eq_append_iff.mp hp
    obtain ⟨q, hq, hlen, havoid⟩ := ih (by omega) hp'
    obtain ⟨hfin, hbound⟩ := hb q.length (by omega) (point b q)
    have hnot : ¬ F ⊆ G.forbidden q.length (point b q) := by
      intro he
      exact hlarge.not_ge ((Set.ncard_le_ncard he hfin).trans hbound)
    obtain ⟨Z, hz, hz'⟩ := Set.not_subset.mp hnot
    have hsZ : Z ∈ s.map Prod.fst := hs.symm ▸ hl Z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hsZ
    exact ⟨e :: q, (List.singleton_sublist.mpr he).append hq, by simp [hlen],
      havoid, hF hz, hz'⟩

/-- Choose one generic tuple in the product indexed by all pairs of a
step and a candidate. The selected subtuple is still jointly generic. -/
theorem Laws.generic_avoiding (H : Laws G) {b : D} {h : ℕ}
    (hb : ∀ i ≤ G.t, ∀ u, (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ h)
    (F : Set (Set B)) (hF : F ⊆ optima G.fiberDefect (G.fiber b))
    (hfin : F.Finite) (hlarge : h < F.ncard) :
    ∃ q, q.length = G.t + 1 ∧ G.Avoids b q ∧ G.Generic b q := by
  classical
  let l := hfin.toFinset.toList
  have hl : ∀ Z, Z ∈ l ↔ Z ∈ F := by simp [l]
  have he : ∀ Z ∈ copies l (G.t + 1), Z ∈ G.fiber b :=
    fun Z hz => (hF ((hl Z).mp (copies_subset l _ hz))).1
  obtain ⟨p, hp, hg⟩ := H.generic_box b _ he
  obtain ⟨q, hq, hn, ha⟩ :=
    select_avoiding hb F hF hlarge l (fun Z hz => (hl Z).mpr hz) le_rfl hp
  exact ⟨q, hn, ha, H.generic_sublist hg hq⟩


/-- Equation `fibertelescope` for every prefix and every projected
optimum containing its box. No containing optimum is fixed during
selection. At length `i`, the loss is at most the dimension of the
projection to the parameter space. -/
theorem Laws.telescope (H : Laws G) {b : D} {q : List (Mark B)} (ha : G.Avoids b q)
    (hg : G.Generic b q) {k : ℕ} (hk : q.length + k = G.t + 1)
    {Y : Set (Points D B)} (hy : Y ∈ G.shadows k) (hsub : box b (labels q) ⊆ Y) :
    (q.length : ℤ) - G.dim (G.forgetMany q.length Y) ≤
      G.defect Y - G.defect (box b (labels q)) := by
  induction q generalizing k Y with
  | nil =>
    have hy₀ : Y ∈ G.power 0 := H.shadows_mem hk hy
    change 0 - G.dim Y ≤ G.defect Y - G.defect {(b, [])}
    rw [Family.defect, Family.defect, H.unit hy₀, H.unit (H.base_point b), H.point_dim]
    omega
  | cons e q ih =>
    simp only [List.length_cons] at hk
    have hnext : q.length + (k + 1) = G.t + 1 := by omega
    have hy' : Y ∈ G.power (q.length + 1) := H.shadows_mem hk hy
    have hf : G.forget Y ∈ G.shadows (k + 1) := ⟨Y, hy, rfl⟩
    have hq := H.generic_sublist hg ((List.Sublist.refl q).cons e)
    obtain ⟨haq, he, hav⟩ := ha
    let P := box b (labels q)
    let u := point b q
    have hp : P ∈ G.power q.length := by
      simpa only [labels, List.length_map] using H.box_mem b _ hq.1
    have hu : u ∈ P := hq.2.1.mem_box b
    change step P e.1 ⊆ Y at hsub
    have hproj : P ⊆ G.forget Y := H.subset_forget (H.nonempty he.1) hsub
    have hprev := ih haq hq hnext hf hproj
    have hs : e.1 ∈ G.sliceLoci Y u :=
      ⟨he.1, (step_mono (Set.singleton_subset_iff.mpr hu) le_rfl).trans hsub⟩
    obtain ⟨W, hw, hzw⟩ := H.component_above hs
    have hlt : e.1 < W := by
      apply lt_of_le_of_ne hzw
      intro h
      apply hav
      unfold Family.forbidden
      rw [show G.t - q.length = k by omega, h]
      exact Set.mem_iUnion₂.mpr ⟨Y, hy, hw⟩
    have hstep := H.defect_step (u := u) hp (box_base b _) hy' hu
      (hg.2.1 e (List.mem_cons_self ..)) he hw hlt hq.2.2 hg.2.2
    change (q.length : ℤ) - G.dim (G.forgetMany q.length (G.forget Y)) ≤
      G.defect (G.forget Y) - G.defect P at hprev
    change ((q.length + 1 : ℕ) : ℤ) - G.dim (G.forgetMany q.length (G.forget Y)) ≤
      G.defect Y - G.defect (step P e.1)
    omega


/-- A finite collection of pairwise distinct fiber optima cannot have
more members than the uniform number of forbidden components. -/
theorem finite_selection_bound (H : Laws G) {h : ℕ}
    (hb : ∀ i ≤ G.t, ∀ u, (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ h)
    {b : D} {F : Set (Set B)} (hF : F ⊆ optima G.fiberDefect (G.fiber b))
    (hfin : F.Finite) : F.ncard ≤ h := by
  by_contra! hlarge
  obtain ⟨q, hlen, ha, hg⟩ := H.generic_avoiding hb F hF hfin hlarge
  have hp : box b (labels q) ∈ G.power (G.t + 1) := by
    simpa only [labels, List.length_map, hlen] using H.box_mem b _ hg.1
  obtain ⟨c, hc⟩ := H.full_bound
  obtain ⟨Y, hy, hsub, hd⟩ :=
    exists_optimal_above G.dim G.defect _ c hc H.full_inc hp
  have htel := H.telescope ha hg (k := 0) (by omega) hy hsub
  rw [hlen] at htel
  have hbase := H.base_dim (H.forgetMany_mem hy.1)
  omega

/-- The same number `h` bounds every fiber, including empty fibers.
Finiteness is part of the conclusion because `ncard` alone takes the
value zero on infinite sets. -/
theorem fiber_optima_bound (H : Laws G) {h : ℕ}
    (hb : ∀ i ≤ G.t, ∀ u, (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ h)
    (b : D) :
    (optima G.fiberDefect (G.fiber b)).Finite ∧ (optima G.fiberDefect (G.fiber b)).ncard ≤ h := by
  rcases (optima G.fiberDefect (G.fiber b)).finite_or_infinite with hf | hi
  · exact ⟨hf, finite_selection_bound H hb le_rfl hf⟩
  · obtain ⟨F, hF, hfin, he⟩ := hi.exists_subset_ncard_eq (h + 1)
    have hbound := finite_selection_bound H hb hF hfin
    omega


/-- Finitely many families with individually bounded finite fibers have
a uniformly bounded union. The sets being counted may overlap. -/
theorem bounded_biUnion {ι A C : Type*} (f : ι → A → Set C) {s : Set ι}
    (hs : s.Finite) (hf : ∀ y ∈ s, ∃ n : ℕ, ∀ u, (f y u).Finite ∧ (f y u).ncard ≤ n) :
    ∃ h : ℕ, ∀ u, (⋃ y ∈ s, f y u).Finite ∧ (⋃ y ∈ s, f y u).ncard ≤ h := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert y s _ _ ih =>
    obtain ⟨n, hn⟩ := hf y (Set.mem_insert _ _)
    obtain ⟨k, hk⟩ := ih (fun y' h => hf y' (Set.mem_insert_of_mem _ h))
    refine ⟨n + k, fun u => ?_⟩
    rw [Set.biUnion_insert]
    exact ⟨(hn u).1.union (hk u).1,
      (Set.ncard_union_le _ _).trans (Nat.add_le_add (hn u).2 (hk u).2)⟩

theorem shadows_finite (hf : (optima G.defect (G.power (G.t + 1))).Finite) (k : ℕ) :
    (G.shadows k).Finite := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.image _

/-- Individual Bézout bounds can depend on the level and the projected
locus. Finiteness of the optima of the full power makes their joint
bound uniform in both the level and the point. -/
theorem forbidden_bound (H : Laws G)
    (hf : (optima G.defect (G.power (G.t + 1))).Finite)
    (hc : ∀ i ≤ G.t, ∀ Y ∈ G.power (i + 1), ∃ n : ℕ, ∀ u,
      (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ n) :
    ∃ h : ℕ, ∀ i ≤ G.t, ∀ u, (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ h := by
  have each : ∀ i ≤ G.t, ∃ k : ℕ, ∀ u,
      (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ k := by
    intro i hi
    apply bounded_biUnion G.components (shadows_finite hf (G.t - i))
    intro Y hY
    exact hc i hi Y (H.shadows_mem (i := i + 1) (by omega) hY)
  suffices aux : ∀ j ≤ G.t, ∃ h : ℕ, ∀ i ≤ j, ∀ u,
      (G.forbidden i u).Finite ∧ (G.forbidden i u).ncard ≤ h from aux G.t le_rfl
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨k, hk⟩ := each 0 hj
    refine ⟨k, fun i hi => ?_⟩
    have he : i = 0 := by omega
    subst i
    exact hk
  | succ j ih =>
    intro hj
    obtain ⟨k, hk⟩ := each (j + 1) hj
    obtain ⟨n, hn⟩ := ih (by omega)
    refine ⟨max k n, fun i hi u => ?_⟩
    by_cases he : i = j + 1
    · subst i
      exact ⟨(hk u).1, (hk u).2.trans (le_max_left _ _)⟩
    · obtain ⟨hfin, hle⟩ := hn i (by omega) u
      exact ⟨hfin, hle.trans (le_max_right _ _)⟩

/-- Uniform finiteness of the optima of all fibers of one family.
The hypothesis `hf` is the earlier finiteness result on the input
`R_{t+1}` over the ground field. The hypothesis `hc` is the individual
component bound from specialized equations. Neither bounds the optima
of the fibers in advance. -/
theorem uniform_fiber_optima (H : Laws G)
    (hf : (optima G.defect (G.power (G.t + 1))).Finite)
    (hc : ∀ i ≤ G.t, ∀ Y ∈ G.power (i + 1), ∃ n : ℕ, ∀ u,
      (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ n) :
    ∃ h : ℕ, ∀ b : D, (optima G.fiberDefect (G.fiber b)).Finite ∧
      (optima G.fiberDefect (G.fiber b)).ncard ≤ h := by
  obtain ⟨h, hb⟩ := forbidden_bound H hf hc
  exact ⟨h, fiber_optima_bound H hb⟩

end ZilberPink.FiberPower
