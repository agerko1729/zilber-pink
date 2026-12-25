import ZilberPink.Spectrum.Accuracy
import ZilberPink.Spectrum.Contraction

/-!
# Tensoring a blocked restriction with an integral array

Extend each local map by the identity on the new labels. This
preserves the blocks and adds at most zero to their alphabet.
The new factor has at most exponential size at every embedding.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {A B : Raw ι K} (Z : Raw ι K) {n : ℕ}

private def zip (A Z : Raw ι K) (n : ℕ) :
    (A.power n).Index × (Z.power n).Index ≃ ((A.times Z).power n).Index where
  toFun u i t := (u.1 i t, u.2 i t)
  invFun u := (fun i t => (u i t).1, fun i t => (u i t).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem zip_val (x : (A.power n).Index) (z : (Z.power n).Index) :
    ((A.times Z).power n).val (zip A Z n (x, z)) = (A.power n).val x * (Z.power n).val z := by
  change (∏ t, A.val (fun i => x i t) * Z.val (fun i => z i t)) = _
  rw [Finset.prod_mul_distrib]
  rfl

open Classical in
private def timesMap (L : Maps A B n) : Maps (A.times Z) (B.times Z) n :=
  fun i x y => if ∀ t, (x t).2 = (y t).2 then L i (fun t => (x t).1) (fun t => (y t).1) else 0

omit [Fintype ι] [DecidableEq ι] in
open Classical in
private theorem times_factors {s d F} {L : Maps A B n} (h : Factors s d F L) :
    Factors s d (insert 0 F) (timesMap Z L) := by
  obtain ⟨P, hp, hd, M, hM, rfl⟩ := h
  refine ⟨P, hp, hd, fun j => timesMap Z (M j), ?_, ?_⟩
  · intro j i x y
    simp only [timesMap]
    split_ifs
    · exact Finset.mem_insert_of_mem (hM ..)
    exact Finset.mem_insert_self ..
  funext i x y
  simp only [timesMap, assemble]
  by_cases he : ∀ t, (x t).2 = (y t).2
  · rw [if_pos he]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_pos (fun t => he (P.pos ⟨j, t⟩))]
  rw [if_neg he]
  obtain ⟨t, ht⟩ := not_forall.mp he
  obtain ⟨⟨j, t⟩, rfl⟩ := P.pos.surjective t
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact if_neg (fun h => ht (h t))

private theorem times_response (L : Maps A B n) (x : (A.power n).Index) (z : (Z.power n).Index) :
    response (timesMap Z L) (zip A Z n (x, z)) = response L x * (Z.power n).val z := by
  classical
  unfold response eval
  rw [← (zip B Z n).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single z]
  · rw [zip_val, mul_assoc]
    have he i : timesMap Z L i (zip A Z n (x, z) i) (zip B Z n (y, z) i) = L i (x i) (y i) := by
      exact if_pos (fun _ => rfl)
    simp only [he]
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have he : timesMap Z L i (zip A Z n (x, z) i) (zip B Z n (y, v) i) = 0 := by
    exact if_neg (fun h => hi (funext h).symm)
  exact congrArg (algebraMap (𝓞 K) K) he

omit [DecidableEq ι] in
theorem power_dyadic [NumberField K] (hZ : ∀ x, ∃ a : 𝓞 K, Z.val x = (a : K)) :
    ∃ e : ℕ, ∀ n x, DyadicBound e n ((Z.power n).val x) := by
  obtain ⟨e, he⟩ := power_entry_bound Z
  choose v hv using hZ
  refine ⟨e, fun n x => ⟨?_, fun σ => he n σ x⟩⟩
  let y (t : Fin n) : Z.Index := fun i => x i t
  refine ⟨2 ^ (e * n) * ∏ t, v (y t), ?_⟩
  change 2 ^ (e * n) * (∏ t, Z.val (y t)) = algebraMap (𝓞 K) K _
  simp only [map_mul, map_pow, map_ofNat, map_prod, hv]

theorem Blocked.times_right [NumberField K] (h : Blocked A B) (Z : Raw ι K)
    (hZ : ∀ x, ∃ a : 𝓞 K, Z.val x = (a : K)) : Blocked (A.times Z) (B.times Z) := by
  classical
  intro u hu w b
  obtain ⟨f, hf⟩ := power_dyadic Z hZ
  obtain ⟨d, e, N, F, hF⟩ := h u hu (w + f) b
  refine ⟨d, e, N, insert 0 F, fun n hn s hs hb => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, hx⟩ := hF n hn s hs hb
  let M := fun j => timesMap Z (L j)
  refine ⟨r, a, M, hr, ha, fun j => times_factors Z (hL j), fun y => ?_⟩
  obtain ⟨⟨x, z⟩, rfl⟩ := (zip A Z n).surjective y
  have he : output a M (zip A Z n (x, z)) = output a L x * (Z.power n).val z := by
    simp only [output, M, times_response, Finset.sum_mul, mul_assoc]
  rw [zip_val, he, ← sub_mul, mul_comm]
  exact Accurate.mul (hf n z) (hx x)

end
end ZilberPink.Spectrum.Raw

/-! ## Blocked comparison after adding a trivial leg -/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Field K]
  {A B : Raw ι K} {n : ℕ}

private def padMaps (L : Maps A B n) : Maps A.pad B.pad n :=
  Option.rec (fun _ _ => 1) L

open Classical in
private theorem pad_factors {s : List (List (Fin n))} {d : ℕ} {F : Finset (𝓞 K)}
    {L : Maps A B n} (h : Factors s d F L) : Factors s d (insert 1 F) (padMaps L) := by
  obtain ⟨P, hP, hd, M, hM, rfl⟩ := h
  refine ⟨P, hP, hd, fun j => padMaps (M j), ?_, ?_⟩
  · intro j i
    cases i with
    | none => exact fun _ _ => Finset.mem_insert_self _ _
    | some i => exact fun x y => Finset.mem_insert_of_mem (hM j i x y)
  funext i
  cases i with
  | none => funext x y; simp [padMaps, assemble]
  | some _ => rfl

variable [Fintype ι] [DecidableEq ι]

private theorem pad_response (L : Maps A B n) (x : (A.pad.power n).Index) :
    response (padMaps L) x = response L (fun i => x (some i)) := by
  let e := (Equiv.piOptionEquivProd (β := (B.pad.power n).site)).symm
  letI : Unique ((B.pad.power n).site none) := inferInstanceAs (Unique (Fin n → Unit))
  unfold response eval
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_option]
  change (1 * ∏ i, (L i (x (some i)) (y i) : K)) * (B.power n).val y = _
  rw [one_mul]

theorem Blocked.pad (h : A.Blocked B) : A.pad.Blocked B.pad := by
  classical
  intro u hu w b
  obtain ⟨d, e, N, F, ht⟩ := h u hu w b
  refine ⟨d, e, N, insert 1 F, fun n hn s hs hb => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := ht n hn s hs hb
  refine ⟨r, a, fun j => padMaps (L j), hr, ha, fun j => pad_factors (hL j), fun x => ?_⟩
  simp only [output, pad_response]
  exact herr (fun i => x (some i))

end
end ZilberPink.Spectrum.Raw

/-!
## Grouping the legs of a blocked comparison

Each new leg contains all the old legs in its fiber. Local
matrix entries multiply over that fiber, including the empty
product when the new leg has no preimage.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  [Field K] (f : ι → τ) {A B : Raw ι K} {n : ℕ}

def merge (f : ι → τ) (A : Raw ι K) : Raw τ K :=
  ⟨fun j => (i : {i // f i = j}) → A.site i, fun x => A.val (fun i => x (f i) ⟨i, rfl⟩)⟩

def mergePowerIndex (A : Raw ι K) (n : ℕ) :
    ((merge f A).power n).Index ≃ (A.power n).Index where
  toFun x i k := x (f i) k ⟨i, rfl⟩
  invFun x j k i := x i k
  left_inv x := by
    funext j k i
    obtain ⟨i, rfl⟩ := i
    rfl
  right_inv _ := rfl

private def mergeMaps (L : Maps A B n) : Maps (merge f A) (merge f B) n :=
  fun j x y => ∏ i : {i // f i = j}, L i (fun k => x k i) (fun k => y k i)

variable [Fintype τ]

private theorem merge_response (L : Maps A B n) (x : ((merge f A).power n).Index) :
    response (mergeMaps f L) x = response L (mergePowerIndex f A n x) := by
  let e := mergePowerIndex f B n
  unfold response eval
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  let u (i : ι) := (L i (mergePowerIndex f A n x i) (e y i) : K)
  change (∏ j, (mergeMaps f L j (x j) (y j) : K)) * _ = (∏ i, u i) * _
  rw [← Fintype.prod_fiberwise f u]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  change algebraMap (𝓞 K) K (∏ i : {i // f i = j}, L i (fun k => x j k i) (fun k => y j k i)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  rfl

open Classical in
private def mergeTable (F : Finset (𝓞 K)) : Finset (𝓞 K) :=
  Finset.univ.image (fun z : Σ j : τ, {i // f i = j} → ↥F => ∏ i, (z.2 i).val)

private theorem merge_factors {s : List (List (Fin n))} {d : ℕ} {F : Finset (𝓞 K)}
    {L : Maps A B n} (h : Factors s d F L) :
    Factors s d (mergeTable f F) (mergeMaps f L) := by
  classical
  obtain ⟨P, hP, hd, M, hM, rfl⟩ := h
  refine ⟨P, hP, hd, fun j => mergeMaps f (M j), ?_, ?_⟩
  · intro b j x y
    let t (i : {i // f i = j}) : ↥F :=
      ⟨M b i (fun k => x k i) (fun k => y k i), hM ..⟩
    exact Finset.mem_image.mpr ⟨⟨j, t⟩, Finset.mem_univ _, rfl⟩
  funext j x y
  simp only [assemble, mergeMaps]
  rw [Finset.prod_comm]

theorem Blocked.merge (h : A.Blocked B) (f : ι → τ) : (merge f A).Blocked (merge f B) := by
  intro u hu w b
  obtain ⟨d, e, N, F, ht⟩ := h u hu w b
  refine ⟨d, e, N, mergeTable f F, fun n hn s hs hb => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := ht n hn s hs hb
  refine ⟨r, a, fun j => mergeMaps f (L j), hr, ha, fun j => merge_factors f (hL j), fun x => ?_⟩
  simp only [output, merge_response]
  exact herr (mergePowerIndex f A n x)

end
end ZilberPink.Spectrum.Raw
