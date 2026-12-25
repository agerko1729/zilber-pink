import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import ZilberPink.Spectrum.Semiring
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Coarsening a prescribed partition

The order of the seed lists is arbitrary. No seed is split. Join
a short initial group to its neighbor.
-/

namespace ZilberPink.Spectrum

variable {α : Type*}

private theorem group_remainder {d : ℕ} (hd : 0 < d) (s : List (List α))
    (h : ∀ u ∈ s, u.length ≤ d) :
    ∃ (u : List (List α)) (t : List (List (List α))),
      u ++ t.flatten = s ∧ u.flatten.length < d ∧
      ∀ v ∈ t, d ≤ v.flatten.length ∧ v.flatten.length ≤ 2*d := by
  induction s with
  | nil => exact ⟨[], [], rfl, hd, by simp⟩
  | cons a s ih =>
    obtain ⟨u, t, he, hu, ht⟩ := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    by_cases hl : (a :: u).flatten.length < d
    · exact ⟨a :: u, t, by rw [List.cons_append, he], hl, ht⟩
    have ha := h a (by simp)
    refine ⟨[], (a :: u) :: t, by simp [he], hd, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with (rfl | hv)
    · refine ⟨Nat.le_of_not_gt hl, ?_⟩
      simp only [List.flatten_cons, List.length_append]
      omega
    exact ht v hv

theorem group_seeds {d : ℕ} (hd : 0 < d) (s : List (List α))
    (h : ∀ u ∈ s, u.length ≤ d) (hs : d ≤ s.flatten.length) :
    ∃ (q : ℕ) (g : Fin q → List (List α)), (List.ofFn g).flatten = s ∧
      ∀ i, d ≤ (g i).flatten.length ∧ (g i).flatten.length ≤ 3*d := by
  obtain ⟨u, t, he, hu, ht⟩ := group_remainder hd s h
  cases t with
  | nil =>
    have : u = s := by simpa using he
    rw [this] at hu
    exact (hu.not_ge hs).elim
  | cons v t =>
    let T := (u ++ v) :: t
    refine ⟨T.length, T.get, ?_, fun i => ?_⟩
    · rw [List.ofFn_get]
      simpa [T, List.append_assoc] using he
    rcases List.mem_cons.mp (List.get_mem T i) with (eq | mem)
    · obtain ⟨h₁, h₂⟩ := ht v (by simp)
      rw [eq, List.flatten_append, List.length_append]
      omega
    obtain ⟨h₁, h₂⟩ := ht _ (List.mem_cons_of_mem _ mem)
    omega

/-- A partition is enumerated in an arbitrary order, as are the elements
of each seed. The permutation condition records coverage without overlap. -/
def Partition {n : ℕ} (s : List (List (Fin n))) : Prop :=
  s.flatten.Perm (List.ofFn id)

variable {n q : ℕ} (g : Fin q → List (List (Fin n)))

def size (j : Fin q) : ℕ := (g j).flatten.length

def position (j : Fin q) : Fin (size g j) → Fin n := (g j).flatten.get

theorem total_size (h : Partition (List.ofFn g).flatten) : ∑ j, size g j = n := by
  have hh := h.length_eq
  rw [List.length_ofFn, List.flatten_flatten, List.length_flatten,
    List.map_map, List.map_ofFn, List.sum_ofFn] at hh
  exact hh

theorem prod_positions {K : Type*} [CommMonoid K]
    (h : Partition (List.ofFn g).flatten) (f : Fin n → K) :
    ∏ j, ∏ i, f (position g j i) = ∏ i, f i := by
  have hh := (h.map f).prod_eq
  rw [List.flatten_flatten, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_map, List.map_ofFn, List.prod_ofFn, List.map_ofFn, List.prod_ofFn] at hh
  refine Eq.trans ?_ hh
  apply Finset.prod_congr rfl
  intro j _
  change ∏ i : Fin (g j).flatten.length, f ((g j).flatten.get i) =
    ((g j).flatten.map f).prod
  rw [← Fin.prod_ofFn]
  change (List.ofFn (f ∘ (g j).flatten.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

end ZilberPink.Spectrum

/-!
## Blocked comparison over a number field

Blocks may contain nonconsecutive seeds. The entries of their local
matrices come from one finite set. Since the lengths are bounded,
only finitely many matrices are needed in the block coordinates.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section

/-- An ordered enumeration of each block. -/
structure Blocks (n : ℕ) where
  q : ℕ
  length : Fin q → ℕ
  pos : (Σ j, Fin (length j)) ≃ Fin n
  nonempty : ∀ j, 0 < length j

/-- No seed is split. -/
def Blocks.coarsens {n : ℕ} (B : Blocks n) (s : List (List (Fin n))) : Prop :=
  ∀ a ∈ s, ∀ x ∈ a, ∀ y ∈ a, (B.pos.symm x).1 = (B.pos.symm y).1

namespace Raw
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

abbrev Maps (A B : Raw ι K) (n : ℕ) :=
  ∀ i, (A.power n).site i → (B.power n).site i → 𝓞 K

variable {A B : Raw ι K} {n r : ℕ}

def assemble (P : Blocks n) (M : ∀ j, Maps A B (P.length j)) : Maps A B n :=
  fun i x y => ∏ j, M j i (fun k => x (P.pos ⟨j, k⟩)) (fun k => y (P.pos ⟨j, k⟩))

def Factors (s : List (List (Fin n))) (d : ℕ) (F : Finset (𝓞 K)) (L : Maps A B n) : Prop :=
  ∃ P : Blocks n, P.coarsens s ∧ (∀ j, P.length j ≤ d) ∧
    ∃ M : ∀ j, Maps A B (P.length j), (∀ j i x y, M j i x y ∈ F) ∧ L = assemble P M

def response (L : Maps A B n) (x : (A.power n).Index) : K :=
  (B.power n).eval (fun i y => (L i (x i) y : K))

def output (a : Fin r → K) (L : Fin r → Maps A B n) (x : (A.power n).Index) : K :=
  ∑ j, a j * response (L j) x

/-- A bound e simultaneous for denominators and all archimedean sizes. -/
def DyadicBound (e n : ℕ) (z : K) : Prop :=
  (∃ a : 𝓞 K, 2^(e*n) * z = (a:K)) ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ 2^(e*n)

/-- The high error is integral and divisible. The residual low error
is small at every embedding, with the same decomposition throughout. -/
def Accurate (w n : ℕ) (z : K) : Prop :=
  ∃ a : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ (z - 2^(w*n) * (a:K))‖ ≤ ((2:ℝ)^(w*n))⁻¹

/-- The block bound, dyadic bound, threshold and alphabet of matrix
entries are fixed before the length and seed partition. Over a number
field apply this test to integral representatives. -/
def Blocked (A B : Raw ι K) : Prop :=
  ∀ u : ℝ, 1 < u → ∀ w b : ℕ, ∃ (d e N : ℕ) (F : Finset (𝓞 K)),
    ∀ n ≥ N, ∀ s : List (List (Fin n)), Partition s → (∀ t ∈ s, t.length ≤ b) →
      ∃ (r : ℕ) (a : Fin r → K) (L : Fin r → Maps A B n), (r:ℝ) ≤ u^n ∧
        (∀ j, DyadicBound e n (a j)) ∧ (∀ j, Factors s d F (L j)) ∧
        ∀ x, Accurate w n ((A.power n).val x - output a L x)

end Raw
end
end ZilberPink.Spectrum

/-! ## Indexing a blocked test by any finite type -/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A B : Raw ι K}
  {m n w d e : ℕ} {limit : ℝ} {F : Finset (𝓞 K)} {s : List (List (Fin n))}

theorem blocked_test {α : Type*} [Fintype α] (a : α → K) (L : α → Maps A B n)
    (hr : (Fintype.card α : ℝ) ≤ limit) (ha : ∀ j, DyadicBound e m (a j))
    (hL : ∀ j, Factors s d F (L j))
    (hz : ∀ x, Accurate w m ((A.power n).val x - ∑ j, a j * response (L j) x)) :
    ∃ (r : ℕ) (a : Fin r → K) (L : Fin r → Maps A B n), (r:ℝ) ≤ limit ∧
      (∀ j, DyadicBound e m (a j)) ∧ (∀ j, Factors s d F (L j)) ∧
      ∀ x, Accurate w m ((A.power n).val x - output a L x) := by
  let f := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, a ∘ f, L ∘ f, hr, fun j => ha _, fun j => hL _, fun x => ?_⟩
  have he : output (a ∘ f) (L ∘ f) x = ∑ j, a j * response (L j) x :=
    f.sum_comp (fun j => a j * response (L j) x)
  rw [he]
  exact hz x

theorem Blocked.of_zero (h : ∀ x, A.val x = 0) : Blocked A B := by
  refine fun u hu w b => ⟨0, 0, 1, ∅, fun n hn s _ _ => ?_⟩
  have hn' : 0 < n := hn
  refine ⟨0, Fin.elim0, Fin.elim0, by simpa using (pow_nonneg (zero_lt_one.trans hu).le n),
    fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x => ⟨0, fun σ => ?_⟩⟩
  have ha : (A.power n).val x = 0 := Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn'⟩ : Fin n)) (h _)
  simp [ha, output]

end
end ZilberPink.Spectrum.Raw

/-!
## Evaluation on disjoint blocks of a tensor power

A partition of the positions identifies full tuples of basis
labels with independent choices of labels in each block.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {n q : ℕ}

private def splitBlocks (B : Raw ι K) (g : Fin q → ℕ) (E : (Σ j, Fin (g j)) ≃ Fin n) :
    (B.power n).Index ≃ (∀ j, (B.power (g j)).Index) where
  toFun y j i t := y i (E ⟨j, t⟩)
  invFun z i t := z (E.symm t).1 i (E.symm t).2
  left_inv y := funext fun i => funext fun t => congrArg (y i) (E.apply_symm_apply t)
  right_inv z := funext fun j => funext fun i => funext fun t =>
    congrArg (fun s : Σ j, Fin (g j) => z s.1 i s.2) (E.symm_apply_apply ⟨j, t⟩)

theorem eval_blocks (A B : Raw ι K) (g : Fin q → ℕ) (E : (Σ j, Fin (g j)) ≃ Fin n)
    (L : ∀ j i, (A.power (g j)).site i → (B.power (g j)).site i → K) (x : (A.power n).Index) :
    (B.power n).eval (fun i y => ∏ j, L j i (fun t => x i (E ⟨j, t⟩)) (fun t => y (E ⟨j, t⟩))) =
      ∏ j, (B.power (g j)).eval (fun i y => L j i (fun t => x i (E ⟨j, t⟩)) y) := by
  let e := splitBlocks B g E
  let f (j : Fin q) (i : ι) := L j i (fun t => x i (E ⟨j, t⟩))
  have hv (y : (B.power n).Index) :
      (B.power n).val y = ∏ j, (B.power (g j)).val (e y j) := by
    change ∏ t, B.val (fun i => y i t) = _
    rw [← E.prod_comp, Fintype.prod_sigma]
    rfl
  change (∑ y, (∏ i, ∏ j, f j i (e y j i)) * (B.power n).val y) =
    ∏ j, ∑ z, (∏ i, f j i (z i)) * (B.power (g j)).val z
  rw [Fintype.prod_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hv, Finset.prod_comm, Finset.prod_mul_distrib]

end
end ZilberPink.Spectrum.Raw
