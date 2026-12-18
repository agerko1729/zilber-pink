import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Short Schreier generators in §3.3

We use the orbit of the marked sheet. Short representatives exist because
the successive sets of reachable sheets grow strictly until they fill the
orbit. No finiteness assumption on the ambient group is needed.
-/

namespace ZilberPink.Energy

variable {G Y : Type*} [Group G] [MulAction G Y] (S : Set G) (y : Y)

/-- Sheets reached by words of length at most `n`. -/
def reached (n : ℕ) : Set Y :=
  {v | ∃ w : List G, (∀ t ∈ w, t ∈ S) ∧ w.length ≤ n ∧ w.prod • y = v}

theorem reached_mono : Monotone (reached S y) := by
  rintro n m h v ⟨w, hw, hl, hv⟩
  exact ⟨w, hw, hl.trans h, hv⟩

theorem reached_subset (n : ℕ) : reached S y n ⊆ MulAction.orbit G y := by
  rintro v ⟨w, _, _, hv⟩
  exact ⟨w.prod, hv⟩

theorem self_reached (n : ℕ) : y ∈ reached S y n :=
  ⟨[], by simp, Nat.zero_le n, by simp⟩

theorem reached_stationary {n : ℕ} (he : reached S y n = reached S y (n + 1))
    (w : List G) (hw : ∀ t ∈ w, t ∈ S) : w.prod • y ∈ reached S y n := by
  induction w with
  | nil => simpa using self_reached S y n
  | cons g w ih =>
    have hg : g ∈ S := hw g (by simp)
    have ht : ∀ t ∈ w, t ∈ S := fun t h => hw t (by simp [h])
    obtain ⟨u, hu, hl, heq⟩ := ih ht
    rw [he]
    refine ⟨g :: u, by simpa using And.intro hg hu, Nat.succ_le_succ hl, ?_⟩
    simp only [List.prod_cons, mul_smul, heq]

/-- A sheet of a finite orbit of size `d` can be reached in at most
`d - 1` steps. -/
theorem short_representative (hfin : (MulAction.orbit G y).Finite)
    (hgen : Submonoid.closure S = ⊤) (g : G) :
    ∃ w : List G, (∀ t ∈ w, t ∈ S) ∧ w.length < (MulAction.orbit G y).ncard ∧
      w.prod • y = g • y := by
  let d := (MulAction.orbit G y).ncard
  have hf (n : ℕ) := hfin.subset (reached_subset S y n)
  have hstat : ∃ n < d, reached S y n = reached S y (n + 1) := by
    by_contra! hn
    have h (i : ℕ) (hi : i ≤ d) : i < (reached S y i).ncard := by
      induction i with
      | zero => exact (Set.ncard_pos (hf 0)).2 ⟨y, self_reached S y 0⟩
      | succ i ih =>
        have hle := reached_mono S y (Nat.le_succ i)
        have hlt := lt_of_le_of_ne hle (hn i hi)
        exact (Nat.succ_le_of_lt (ih (by omega))).trans_lt (Set.ncard_lt_ncard hlt (hf _))
    exact (not_lt_of_ge (Set.ncard_le_ncard (reached_subset S y d) hfin)) (h d le_rfl)
  obtain ⟨n, hn, he⟩ := hstat
  have hg : g ∈ Submonoid.closure S := by simp [hgen]
  obtain ⟨u, hu, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
  obtain ⟨w, hw, hl, heq⟩ := reached_stationary S y he u hu
  exact ⟨w, hw, hl.trans_lt hn, heq⟩

/-- Loops of length at most `2d-1` based at the marked sheet. -/
def shortLoops : Set G :=
  {g | g • y = y ∧ ∃ w : List G, (∀ t ∈ w, t ∈ S) ∧
    w.length < 2 * (MulAction.orbit G y).ncard ∧ w.prod = g}

/-- The short loops generate the stabilizer. The alphabet includes inverses.
The proof uses the factors `v⁻¹ g u` obtained by crossing a single edge
between sheets with short representatives `u` and `v`. -/
theorem shortLoops_generate (hfin : (MulAction.orbit G y).Finite)
    (hgen : Submonoid.closure S = ⊤) (hinv : ∀ t ∈ S, t⁻¹ ∈ S) :
    Subgroup.closure (shortLoops S y) = MulAction.stabilizer G y := by
  let d := (MulAction.orbit G y).ncard
  let H := Subgroup.closure (shortLoops S y)
  have hd : 0 < d := (Set.ncard_pos hfin).2 ⟨y, MulAction.mem_orbit_self y⟩
  have hrel (v w : List G) (hv : ∀ t ∈ v, t ∈ S) (hw : ∀ t ∈ w, t ∈ S)
      (hl : v.length + w.length < 2 * d) (he : v.prod • y = w.prod • y) :
      v.prod⁻¹ * w.prod ∈ H := by
    apply Subgroup.subset_closure
    refine ⟨by rw [mul_smul, ← he, inv_smul_smul], (v.map (fun t => t⁻¹)).reverse ++ w,
      ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
        exact hinv z (hv z hz)
      · exact hw t ht
    · simpa only [List.length_append, List.length_reverse, List.length_map] using hl
    · rw [List.prod_append, ← List.prod_inv_reverse]
  have hall (w : List G) (hw : ∀ t ∈ w, t ∈ S) (v : List G)
      (hv : ∀ t ∈ v, t ∈ S) (hl : v.length < d) (he : v.prod • y = w.prod • y) :
      v.prod⁻¹ * w.prod ∈ H := by
    induction w generalizing v with
    | nil => exact hrel v [] hv hw (by simp only [List.length_nil]; omega) he
    | cons g w ih =>
      have hg : g ∈ S := hw g (by simp)
      have ht : ∀ t ∈ w, t ∈ S := fun t h => hw t (by simp [h])
      obtain ⟨u, hu, hu', he'⟩ := short_representative S y hfin hgen w.prod
      change u.length < d at hu'
      have hr := hrel v (g :: u) hv (by simpa using And.intro hg hu)
        (by simp only [List.length_cons]; omega)
        (by simpa only [List.prod_cons, mul_smul, he'] using he)
      have hs := H.mul_mem hr (ih ht u hu hu' he')
      simpa only [List.prod_cons, mul_assoc, mul_inv_cancel_left] using hs
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact fun _ hg => hg.1
  · intro g hg
    have hgs : g ∈ Submonoid.closure S := by simp [hgen]
    obtain ⟨w, hw, rfl⟩ := Submonoid.exists_list_of_mem_closure hgs
    change w.prod • y = y at hg
    have h := hall w hw [] (by simp) hd (by simpa using hg.symm)
    simpa only [List.prod_nil, inv_one, one_mul] using h

/-- Loops on a two-stage cover measured in the generators of the base.
`J` represents the first cover and `K` a subgroup of its based group. -/
def coverLoops (J : Subgroup G) (K : Subgroup J) : Set J :=
  {g | g ∈ K ∧ ∃ w : List G, (∀ t ∈ w, t ∈ S) ∧
    w.length < 2 * (J.index * K.index) ∧ w.prod = (g : G)}

/-- On the two-stage cover the word bound uses the product of the two
finite indices. The base group need not act on complex characters. -/
theorem coverLoops_generate (J : Subgroup G) (K : Subgroup J)
    (hJ : J.index ≠ 0) (hK : K.index ≠ 0)
    (hgen : Submonoid.closure S = ⊤) (hinv : ∀ t ∈ S, t⁻¹ ∈ S) :
    Subgroup.closure (coverLoops S J K) = K := by
  let H := K.map J.subtype
  have he : H.index = J.index * K.index := by
    rw [show H = K.map J.subtype from rfl, Subgroup.index_map_subtype, mul_comm]
  have hH : H.index ≠ 0 := by rw [he]; exact mul_ne_zero hJ hK
  let y : G ⧸ H := (1 : G)
  have hstab : MulAction.stabilizer G y = H := MulAction.stabilizer_quotient H
  have hd : (MulAction.orbit G y).ncard = H.index := by
    rw [← MulAction.index_stabilizer, hstab]
  have hf := Set.finite_of_ncard_ne_zero (show (MulAction.orbit G y).ncard ≠ 0 by rwa [hd])
  have hwords : J.subtype '' coverLoops S J K = shortLoops S y := by
    ext g
    change (∃ z ∈ coverLoops S J K, (z : G) = g) ↔
      g ∈ MulAction.stabilizer G y ∧ ∃ w : List G, (∀ t ∈ w, t ∈ S) ∧
        w.length < 2 * (MulAction.orbit G y).ncard ∧ w.prod = g
    rw [hd, he, hstab]
    constructor
    · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hw⟩
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      exact ⟨z, ⟨hz, hw⟩, rfl⟩
  apply Subgroup.map_injective J.subtype_injective
  rw [MonoidHom.map_closure, hwords, shortLoops_generate S y hf hgen hinv, hstab]

end ZilberPink.Energy
