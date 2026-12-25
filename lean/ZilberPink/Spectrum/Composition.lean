import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm
import ZilberPink.Spectrum.Accuracy
import Mathlib.Data.Real.Sqrt

/-! # Using one block partition as the seeds of another -/

namespace ZilberPink.Spectrum.Blocks
noncomputable section
variable {n : ℕ} (P Q : Blocks n)

def seeds : List (List (Fin n)) := List.ofFn (fun j => List.ofFn (fun k => P.pos ⟨j, k⟩))

theorem seeds_partition : Partition P.seeds := by
  have hl : P.seeds.flatten.length = n := by
    have h := Fintype.card_congr P.pos
    simp only [Fintype.card_sigma, Fintype.card_fin] at h
    simpa only [seeds, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, List.length_ofFn] using h
  have hs : List.ofFn (id : Fin n → Fin n) ⊆ P.seeds.flatten := by
    intro x _
    obtain ⟨⟨j, k⟩, rfl⟩ := P.pos.surjective x
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  obtain ⟨l, h, g⟩ := (List.nodup_ofFn.mpr Function.injective_id).subperm hs
  have he := g.eq_of_length_le (by rw [hl, h.length_eq, List.length_ofFn])
  rw [he] at h
  exact h

theorem seeds_size {d : ℕ} (h : ∀ j, P.length j ≤ d) : ∀ t ∈ P.seeds, t.length ≤ d := by
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  simpa using h j

def parent (j : Fin P.q) : Fin Q.q :=
  (Q.pos.symm (P.pos ⟨j, ⟨0, P.nonempty j⟩⟩)).1

theorem parent_eq (h : Q.coarsens P.seeds) (x : Fin n) :
    P.parent Q (P.pos.symm x).1 = (Q.pos.symm x).1 := by
  obtain ⟨⟨j, k⟩, rfl⟩ := P.pos.surjective x
  rw [P.pos.symm_apply_apply]
  exact h _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (List.mem_ofFn.mpr ⟨_, rfl⟩) _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

theorem coarsens_trans {s : List (List (Fin n))} (hp : P.coarsens s) (hq : Q.coarsens P.seeds) :
    Q.coarsens s := by
  intro t ht x hx y hy
  rw [← P.parent_eq Q hq x, ← P.parent_eq Q hq y, hp t ht x hx y hy]

abbrev children (j : Fin Q.q) := {k : Fin P.q // P.parent Q k = j}

theorem nesting (h : Q.coarsens P.seeds) :
    ∃ g : ∀ j (k : P.children Q j), Fin (P.length k) → Fin (Q.length j),
      (∀ j k t, Q.pos ⟨j, g j k t⟩ = P.pos ⟨k.val, t⟩) ∧
        ∀ j, Fintype.card (P.children Q j) ≤ Q.length j := by
  have hx (j) (k : P.children Q j) (t : Fin (P.length k)) :
      ∃ u : Fin (Q.length j), Q.pos ⟨j, u⟩ = P.pos ⟨k.val, t⟩ := by
    obtain ⟨⟨a, b⟩, he⟩ := Q.pos.surjective (P.pos ⟨k.val, t⟩)
    have ht := P.parent_eq Q h (P.pos ⟨k.val, t⟩)
    rw [P.pos.symm_apply_apply, ← he, Q.pos.symm_apply_apply] at ht
    have : a = j := ht.symm.trans k.property
    subst a
    exact ⟨b, he⟩
  choose g hg using hx
  refine ⟨g, hg, fun j => ?_⟩
  let f := fun k : P.children Q j => g j k ⟨0, P.nonempty k⟩
  have hi : Function.Injective f := by
    intro a b hab
    have ht := congrArg (fun t => Q.pos ⟨j, t⟩) hab
    simp only [f, hg] at ht
    exact Subtype.ext (congrArg Sigma.fst (P.pos.injective ht))
  simpa using Fintype.card_le_of_injective f hi

def words (α : Type) : (Fin n → α) ≃ (∀ j, Fin (P.length j) → α) where
  toFun x j t := x (P.pos ⟨j, t⟩)
  invFun y t := y (P.pos.symm t).1 (P.pos.symm t).2
  left_inv x := funext fun t => congrArg x (P.pos.apply_symm_apply t)
  right_inv y := funext fun j => funext fun t =>
    congrArg (fun s : Σ j, Fin (P.length j) => y s.1 s.2) (P.pos.symm_apply_apply ⟨j, t⟩)

end
end ZilberPink.Spectrum.Blocks

/-!
## Composition over nested blocks

Each larger block contains at most its length in smaller blocks.
Summing over the middle word then separates into independent sums
over the larger blocks.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [Field K]
variable {A B C : Raw ι K} {n : ℕ}

private theorem alphabet (B : Raw ι K) (d : ℕ) (F G : Finset (𝓞 K)) :
    ∃ H : Finset (𝓞 K), ∀ (m : ℕ), m ≤ d → ∀ (J : Type) [Fintype J],
      Fintype.card J ≤ d → ∀ (i : ι) (u : (B.power m).site i → J → 𝓞 K) (v : (B.power m).site i → 𝓞 K),
      (∀ y k, u y k ∈ F) → (∀ y, v y ∈ G) → (∑ y, (∏ k, u y k) * v y) ∈ H := by
  classical
  let T := Σ m : Fin (d+1), Σ j : Fin (d+1), Σ i : ι, (B.power m.val).site i → (Fin j.val → ↥F) × ↥G
  let f : T → 𝓞 K := fun ⟨_, _, _, t⟩ => ∑ y, (∏ k, ((t y).1 k).val) * (t y).2.val
  refine ⟨Finset.univ.image f, fun m hm J _ hj i u v hu hv => ?_⟩
  let e := (Fintype.equivFin J).symm
  let t : T := ⟨⟨m, Nat.lt_succ_of_le hm⟩, ⟨_, Nat.lt_succ_of_le hj⟩, i,
    fun y => (fun k => ⟨u y (e k), hu y (e k)⟩, ⟨v y, hv y⟩)⟩
  refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
  exact Finset.sum_congr rfl fun y _ => congrArg (· * v y) (e.prod_comp (u y))

omit [Fintype ι] in
private theorem assemble_comp (P : Blocks n)
    (M : ∀ j, Maps A B (P.length j)) (N : ∀ j, Maps B C (P.length j)) :
    (fun i x z => ∑ y, assemble P M i x y * assemble P N i y z) =
      assemble P (fun j i x z => ∑ y, M j i x y * N j i y z) := by
  funext i x z
  let e : (B.power n).site i ≃ (∀ j, (B.power (P.length j)).site i) := P.words (B.site i)
  unfold assemble
  rw [Fintype.prod_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- The alphabet is independent of the outer tensors and of both partitions. -/
theorem factors_comp (B : Raw ι K) (d : ℕ) (F G : Finset (𝓞 K)) :
    ∃ H : Finset (𝓞 K), ∀ {A C : Raw ι K} {n : ℕ} {s : List (List (Fin n))}
      (P : Blocks n), P.coarsens s → ∀ M : ∀ j, Maps A B (P.length j),
      (∀ j i x y, M j i x y ∈ F) → ∀ N : Maps B C n, Factors P.seeds d G N →
      Factors s d H (fun i x z => ∑ y, assemble P M i x y * N i y z) := by
  obtain ⟨H, hH⟩ := alphabet B d F G
  refine ⟨H, ?_⟩
  intro A C n s P hP M hM N hN
  obtain ⟨Q, hQ, hd, L, hL, rfl⟩ := hN
  obtain ⟨g, hg, hc⟩ := P.nesting Q hQ
  let U (j : Fin Q.q) (k : P.children Q j) : Maps A B (Q.length j) :=
    fun i x y => M k i (fun t => x (g j k t)) (fun t => y (g j k t))
  let V (j : Fin Q.q) : Maps A B (Q.length j) := fun i x y => ∏ k, U j k i x y
  have he : assemble P M = assemble Q V := by
    funext i x y
    simp only [assemble, V, U, hg]
    exact (Fintype.prod_fiberwise (P.parent Q)
      (fun k => M k i (fun t => x (P.pos ⟨k, t⟩)) (fun t => y (P.pos ⟨k, t⟩)))).symm
  refine ⟨Q, P.coarsens_trans Q hP hQ, hd, fun j i x z => ∑ y, V j i x y * L j i y z, ?_, ?_⟩
  · intro j i x z
    exact hH _ (hd j) _ ((hc j).trans (hd j)) i (fun y k => U j k i x y) (fun y => L j i y z)
      (fun y k => hM _ _ _ _) (fun y => hL _ _ _ _)
  rw [he, assemble_comp]

end
end ZilberPink.Spectrum.Raw

/-!
## Blocked comparison is transitive

Use the blocks of each outer summand as seeds for its inner test.
Split the allowed rate in half and choose the inner precision last.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]
  {A B C : Raw ι K}

theorem Blocked.trans (h : Blocked A B) (k : Blocked B C) : Blocked A C := by
  intro u hu w b
  let v := Real.sqrt u
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt zero_le_one hu
  have he : v*v = u := Real.mul_self_sqrt (zero_le_one.trans hu.le)
  obtain ⟨d, e, N, F, h⟩ := h v hv (w+1) b
  obtain ⟨D, hD⟩ := substitution A B v e F
  obtain ⟨f, l, T, G, k⟩ := k v hv (w+1+D) d
  obtain ⟨H, hH⟩ := factors_comp B f F G
  refine ⟨f, e+l, max N T + 1, H, fun n hn s hs hsize => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, hx⟩ := h n (by omega) s hs hsize
  have inner (j : Fin r) : ∃ (m : ℕ) (c : Fin m → K) (M : Fin m → Maps B C n),
      (m:ℝ) ≤ v^n ∧ (∀ i, DyadicBound l n (c i)) ∧
      (∀ i, Factors s f H (composeMaps (L j) (M i))) ∧
      ∀ y, Accurate (w+1+D) n ((B.power n).val y - output c M y) := by
    obtain ⟨P, hP, hp, U, hU, hu'⟩ := hL j
    obtain ⟨m, c, M, hm, hc, hM, hy⟩ := k n (by omega) P.seeds P.seeds_partition (P.seeds_size hp)
    refine ⟨m, c, M, hm, hc, fun i => ?_, hy⟩
    rw [hu']
    exact hH P hP U hU _ (hM i)
  choose m c M hm hc hM hy using inner
  let I := Σ i, Fin (m i)
  have hcard : (Fintype.card I : ℝ) ≤ u^n := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (Finset.sum_le_sum (fun i _ => hm i)).trans ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← he, mul_pow]
    exact mul_le_mul_of_nonneg_right hr (pow_nonneg (zero_le_one.trans hv.le) n)
  refine blocked_test (fun t : I => a t.1 * c t.1 t.2) (fun t => composeMaps (L t.1) (M t.1 t.2))
    hcard (fun t => (ha _).mul (hc _ _)) (fun t => hM _ _) (fun x => ?_)
  have hz := hD a L m c M hr ha hL hy x
  simpa only [sub_add_sub_cancel] using Accurate.add (by omega) (hx x) hz

end
end ZilberPink.Spectrum.Raw
