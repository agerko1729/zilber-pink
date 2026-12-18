import ZilberPink.FiberPower

/-!
# A family over a point

Only the first power is used in the arithmetic comparison.
To satisfy the laws on all powers, take boxes of eligible
factors and sum the two labels over the slots. These higher
powers are formal boxes. No additivity of Hodge dimensions
for joint variations is asserted.
-/

namespace ZilberPink.FiberPower.BoxFamily

open Set

variable {X : Type} {U V : Set (Points Unit X)} {Z W : Set X}

private theorem extend_inj {u v : Points Unit X} {x y : X} (h : extend u x = extend v y) :
    u = v ∧ x = y := by
  obtain ⟨hx, ht⟩ := List.cons.inj (congrArg Prod.snd h)
  exact ⟨Prod.ext (Subsingleton.elim _ _) ht, hx⟩

private theorem step_nonempty (hu : U.Nonempty) (hz : Z.Nonempty) : (step U Z).Nonempty := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨z, hz⟩ := hz
  exact ⟨_, u, hu, z, hz, rfl⟩

private theorem step_le (hn : (step U Z).Nonempty) (h : step U Z ⊆ step V W) : U ⊆ V ∧ Z ⊆ W := by
  obtain ⟨_, u, hu, z, hz, _⟩ := hn
  have hm (u) (hu : u ∈ U) (z) (hz : z ∈ Z) : u ∈ V ∧ z ∈ W := by
    obtain ⟨v, hv, w, hw, he⟩ := h ⟨u, hu, z, hz, rfl⟩
    obtain ⟨rfl, rfl⟩ := extend_inj he
    exact ⟨hv, hw⟩
  exact ⟨fun v hv => (hm v hv z hz).1, fun w hw => (hm u hu w hw).2⟩

private theorem step_singleton (u : Points Unit X) (x : X) : step {u} {x} = {extend u x} := by
  ext; simp [step, eq_comm]

private theorem nil_not_step : ((), []) ∉ step U Z := by
  rintro ⟨u, _, x, _, he⟩
  exact List.cons_ne_nil x u.2 (congrArg Prod.snd he)

private theorem box_inj {l m : List (Set X)} (hn : (box () l).Nonempty) (he : box () l = box () m) :
    l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons W m => exact (nil_not_step (he.subset rfl)).elim
  | cons Z l ih =>
    cases m with
    | nil => exact (nil_not_step (he.symm.subset rfl)).elim
    | cons W m =>
      obtain ⟨hl, hz⟩ := step_le hn he.subset
      obtain ⟨hm, hw⟩ := step_le (hn.mono he.subset) he.symm.subset
      obtain ⟨_, u, hu, _⟩ := hn
      rw [Subset.antisymm hz hw, ih ⟨u, hu⟩ (Subset.antisymm hl hm)]

noncomputable def total (f : Set X → ℤ) (U : Set (Points Unit X)) : ℤ := by
  classical
  exact if h : ∃ l, box () l = U then (h.choose.map f).sum else 0

theorem total_box (f : Set X → ℤ) (l : List (Set X)) (hn : (box () l).Nonempty) :
    total f (box () l) = (l.map f).sum := by
  have h : ∃ m, box () m = box () l := ⟨l, rfl⟩
  rw [total, dif_pos h, ← box_inj hn h.choose_spec.symm]

variable (F : Set (Set X)) (a d : Set X → ℤ)

def factors (l : List (Set X)) : Prop := ∀ Z ∈ l, Z ∈ F

@[simp] theorem factors_cons {l : List (Set X)} : factors F (Z :: l) ↔ Z ∈ F ∧ factors F l := by
  simp [factors]

noncomputable def family : Family Unit X where
  t := 0
  fiber _ := F
  power i := {U | ∃ l, l.length = i ∧ factors F l ∧ box () l = U}
  closure := id
  a := total a
  dim := total d
  aB := a
  dimB := d

theorem power_one : (family F a d).power 1 = (fun Z => box () [Z]) '' F := by
  ext U
  constructor
  · rintro ⟨l, hl, hf, rfl⟩
    obtain ⟨Z, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨Z, hf _ (by simp), rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨[Z], rfl, by simpa [factors], rfl⟩

theorem total_single (f : Set X → ℤ) (hn : Z.Nonempty) : total f (box () [Z]) = f Z := by
  rw [total_box f [Z] (step_nonempty (singleton_nonempty _) hn)]
  simp

variable {F a d} (hne : ∀ Z ∈ F, Z.Nonempty)

include hne in
private theorem nonempty {l : List (Set X)} (hl : factors F l) : (box () l).Nonempty := by
  induction l with
  | nil => exact singleton_nonempty _
  | cons Z l ih =>
    obtain ⟨hz, hl⟩ := (factors_cons F).mp hl
    exact step_nonempty (ih hl) (hne Z hz)

private theorem project_box (p : Projection) (l : List (Set X)) (hn : (box () l).Nonempty) :
    p.run '' box () l = box () (p.slots l) := by
  induction l generalizing p with
  | nil => cases p <;> exact image_singleton
  | cons Z l ih =>
    obtain ⟨_, u, hu, x, hx, _⟩ := hn
    cases p with
    | all => exact image_id' _
    | none =>
      apply Subset.antisymm
      · rintro _ ⟨v, _, rfl⟩; rfl
      · exact singleton_subset_iff.mpr ⟨_, ⟨u, hu, x, hx, rfl⟩, rfl⟩
    | keep p => exact (image_keep p _ _).trans (congrArg (fun U => step U Z) (ih p ⟨u, hu⟩))
    | drop p => exact (image_drop p _ ⟨x, hx⟩).trans (ih p ⟨u, hu⟩)

private theorem total_project (p : Projection) (l : List (Set X)) (hn : (box () l).Nonempty) :
    total a (p.run '' box () l) = ((p.slots l).map a).sum := by
  have he := project_box p l hn
  rw [he, total_box a _ (he ▸ hn.image _)]

include hne in
private theorem sums_mono (hm : ∀ Z ∈ F, ∀ W ∈ F, Z ⊆ W → a Z ≤ a W)
    {l m : List (Set X)} (hl : factors F l) (hr : factors F m) (h : box () l ⊆ box () m)
    (p : Projection) :
    (l.map a).sum ≤ (m.map a).sum ∧
      (l.map a).sum - ((p.slots l).map a).sum ≤ (m.map a).sum - ((p.slots m).map a).sum := by
  induction l generalizing m p with
  | nil =>
    cases m with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons W m => exact (nil_not_step (h rfl)).elim
  | cons Z l ih =>
    have hn := nonempty hne hl
    cases m with
    | nil =>
      obtain ⟨u, hu⟩ := hn
      exact (nil_not_step ((mem_singleton_iff.mp (h hu)) ▸ hu)).elim
    | cons W m =>
      obtain ⟨hs, hzw⟩ := step_le hn h
      obtain ⟨hz, hl⟩ := (factors_cons F).mp hl
      obtain ⟨hw, hr⟩ := (factors_cons F).mp hr
      have h₁ := hm Z hz W hw hzw
      have hi := ih hl hr hs
      have h₂ := (hi .all).1
      cases p with
      | all | none => simp only [Projection.slots, List.map_cons, List.sum_cons]; omega
      | keep p | drop p =>
        have h₃ := (hi p).2
        simp only [Projection.slots, List.map_cons, List.sum_cons]
        omega

private theorem point_box (hs : ∀ Z ∈ F, ∀ x ∈ Z, {x} ∈ F)
    {l : List (Set X)} (hl : factors F l) {u : Points Unit X} (hu : u ∈ box () l) :
    {u} ∈ (family F a d).power l.length := by
  induction l generalizing u with
  | nil =>
    have he : u = ((), []) := hu
    exact ⟨[], rfl, hl, he ▸ rfl⟩
  | cons Z l ih =>
    obtain ⟨v, hv, x, hx, rfl⟩ := hu
    obtain ⟨hz, hl⟩ := (factors_cons F).mp hl
    obtain ⟨m, hm, hf, he⟩ := ih hl hv
    refine ⟨{x} :: m, congrArg Nat.succ hm, (factors_cons F).mpr ⟨hs _ hz _ hx, hf⟩, ?_⟩
    rw [box, he, step_singleton]

include hne in
private theorem generic (hs : ∀ Z ∈ F, ∀ x ∈ Z, {x} ∈ F)
    (hg : ∀ Z ∈ F, ∃ x ∈ Z, a {x} = a Z) {l : List (Set X)} (hl : factors F l) :
    ∃ u ∈ box () l, total a {u} = total a (box () l) := by
  induction l with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons Z l ih =>
    obtain ⟨hz, hl'⟩ := (factors_cons F).mp hl
    obtain ⟨x, hx, he⟩ := hg _ hz
    obtain ⟨u, hu, hv⟩ := ih hl'
    obtain ⟨m, _, hm, he'⟩ := point_box (a := a) (d := a) hs hl' hu
    have h₁ : box () ({x} :: m) = {extend u x} := by rw [box, he', step_singleton]
    refine ⟨extend u x, ⟨u, hu, x, hx, rfl⟩, ?_⟩
    rw [← he', total_box a m (nonempty hne hm), total_box a l (nonempty hne hl')] at hv
    rw [← h₁, total_box _ _ (h₁.symm ▸ singleton_nonempty _), total_box _ _ (nonempty hne hl)]
    simp only [List.map_cons, List.sum_cons, he, hv]

include hne in
private theorem component_eq (hZ : Z ∈ F) {u : Points Unit X}
    (hW : W ∈ (family F a d).components (step U Z) u) : W = Z := by
  obtain ⟨hu, hw⟩ := step_le (step_nonempty (singleton_nonempty u) (hne W hW.1.1)) hW.1.2
  by_contra h
  exact hW.2 Z ⟨hZ, step_mono hu le_rfl⟩ (lt_of_le_of_ne hw h)

include hne in
theorem components_bound (j : ℕ) (Y : Set (Points Unit X)) (hY : Y ∈ (family F a d).power (j + 1)) :
    ∃ m : ℕ, ∀ u, ((family F a d).components Y u).Finite ∧ ((family F a d).components Y u).ncard ≤ m := by
  obtain ⟨_ | ⟨Z, l⟩, hl, hf, rfl⟩ := hY
  · simp at hl
  refine ⟨1, fun u => ?_⟩
  have h : (family F a d).components (box () (Z :: l)) u ⊆ {Z} :=
    fun W hw => component_eq hne ((factors_cons F).mp hf).1 hw
  exact ⟨(finite_singleton _).subset h, (ncard_le_ncard h (finite_singleton _)).trans_eq (ncard_singleton _)⟩

private theorem forget_cons (l : List (Set X)) (hz : Z.Nonempty) :
    (family F a d).forget (box () (Z :: l)) = box () l :=
  (image_drop .all _ hz).trans (image_id' _)

private theorem zero_total (f : Set X → ℤ) : total f {((), [])} = 0 :=
  total_box f [] (singleton_nonempty _)

include hne in
theorem laws (hs : ∀ Z ∈ F, ∀ x ∈ Z, {x} ∈ F)
    (hm : ∀ Z ∈ F, ∀ W ∈ F, Z ⊆ W → a Z ≤ a W)
    (hg : ∀ Z ∈ F, ∃ x ∈ Z, a {x} = a Z)
    (hb : ∃ c, ∀ Z ∈ F, d Z ≤ c) (hi : ∀ Z ∈ F, ∀ W ∈ F, Z < W → d Z < d W) :
    Laws (family F a d) where
  extensive _ := le_rfl
  closed _ := rfl
  forget_mem := by
    rintro i Y ⟨_ | ⟨Z, l⟩, hl, hf, rfl⟩
    · simp at hl
    obtain ⟨hz, hf⟩ := (factors_cons F).mp hf
    exact ⟨l, Nat.succ.inj hl, hf, (forget_cons l (hne Z hz)).symm⟩
  base_point _ := ⟨[], rfl, by simp [factors], rfl⟩
  point_mem := by
    rintro i Y u ⟨l, rfl, hl, rfl⟩ hu
    exact point_box hs hl hu
  nonempty h := hne _ h
  step_mem := by
    rintro i b Y W ⟨l, rfl, hl, rfl⟩ _ hW
    exact ⟨W :: l, rfl, (factors_cons F).mpr ⟨hW, hl⟩, rfl⟩
  mono := by
    rintro i U V ⟨l, _, hl, rfl⟩ ⟨m, _, hr, rfl⟩ h
    change total a _ ≤ total a _
    rw [total_box _ _ (nonempty hne hl), total_box _ _ (nonempty hne hr)]
    exact (sums_mono hne hm hl hr h .all).1
  increment := by
    rintro p i U V ⟨l, _, hl, rfl⟩ ⟨m, _, hr, rfl⟩ h
    change total a _ - total a (p.run '' box () l) ≤ total a _ - total a (p.run '' box () m)
    rw [total_box _ _ (nonempty hne hl), total_box _ _ (nonempty hne hr),
      total_project _ _ (nonempty hne hl), total_project _ _ (nonempty hne hr)]
    exact (sums_mono hne hm hl hr h p).2
  generic := by
    rintro i Y ⟨l, _, hl, rfl⟩
    exact generic hne hs hg hl
  unit := by
    rintro Y ⟨l, hl, _, rfl⟩
    rw [List.length_eq_zero_iff.mp hl]
    exact zero_total _
  single h := total_single a (hne _ h)
  base_dim := by
    rintro Y ⟨l, hl, _, rfl⟩
    rw [List.length_eq_zero_iff.mp hl]
    exact (zero_total d).le
  point_dim _ := zero_total d
  step_dim := by
    rintro i b Y W ⟨l, _, hl, rfl⟩ _ hw
    change total d (box () (W :: l)) = total d (box () l) + d W
    rw [total_box d _ (nonempty hne ((factors_cons F).mpr ⟨hw, hl⟩)), total_box d _ (nonempty hne hl)]
    exact add_comm _ _
  full_bound := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨c, ?_⟩
    rw [show (family F a d).t + 1 = 1 from rfl, power_one]
    rintro _ ⟨Z, hZ, rfl⟩
    exact (total_single d (hne Z hZ)).le.trans (hc Z hZ)
  full_inc := by
    rw [show (family F a d).t + 1 = 1 from rfl, power_one]
    rintro _ ⟨Z, hz, rfl⟩ _ ⟨W, hw, rfl⟩ h
    have hsub := (step_le (step_nonempty (singleton_nonempty _) (hne Z hz)) h.le).2
    have hlt := lt_of_le_of_ne hsub (fun he => h.ne (congrArg (fun A => box () [A]) he))
    change total d (box () [Z]) < total d (box () [W])
    rw [total_single d (hne Z hz), total_single d (hne W hw)]
    exact hi Z hz W hw hlt
  fiber_bound _ := hb
  fiber_inc _ := hi
  fiber_dim := by
    rintro i Y u W ⟨_ | ⟨Z, l⟩, hl, hf, rfl⟩ hw
    · simp at hl
    obtain ⟨hz, hf'⟩ := (factors_cons F).mp hf
    rw [component_eq hne hz hw, forget_cons l (hne Z hz)]
    change total d _ - total d _ ≤ d Z
    rw [total_box d _ (nonempty hne hf), total_box d _ (nonempty hne hf')]
    simp

end ZilberPink.FiberPower.BoxFamily
