import ZilberPink.Spectrum.Local.Norms
import Mathlib.Algebra.Polynomial.Coeff
import ZilberPink.Spectrum.Boundary.Estimates

/-!
# Products of placed arrays and their power formats
-/

namespace ZilberPink.Spectrum.Raw
open private packed packed_eq from ZilberPink.Spectrum.Boundary.Types
noncomputable section
variable {τ κ : Type} {K : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Field K]
    {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ) (A : Raw κ K)

def grid : Raw τ K := B.times (packed fun b => merge (ψ b) A)

/-- Put an independent array of entries on each tile power. -/
def gridVal (n : ℕ) (u : Fin t → (A.power n).Index → K) (x : ((grid B ψ A).power n).Index) : K :=
  (B.power n).val (fun i j => (x i j).1) *
    ∏ b, u b (fun i j => (x (ψ b i) j).2 b ⟨i,rfl⟩)

def gridType (e z : A.Index → K) (n : ℕ) (v : Fin t → Fin (n+1)) :=
  gridVal B ψ A n (fun b => typeSum A e z n (v b).val)

/-- Select terms by their total number of occurrences of the second array. -/
def gridSum (e z : A.Index → K) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((grid B ψ A).power n).Index → K :=
  ∑ v : Fin t → Fin (n+1), if P (∑ b, (v b).val) then gridType B ψ A e z n v else 0

omit [Fintype τ] in
theorem grid_relabel (n : ℕ) (u : Fin t → (A.power n).Index → K) :
    {(grid B ψ A).power n with val := gridVal B ψ A n u}.Relabel
      ((B.power n).times (packed fun b => merge (ψ b) {A.power n with val := u b})) := by
  let H (i : τ) := ∀ b, (x : {x // ψ b x = i}) → A.site x.val
  let h (i : τ) : (Fin n → B.site i × H i) ≃
      (Fin n → B.site i) × (∀ b, (x : {x // ψ b x = i}) → Fin n → A.site x.val) :=
    { toFun := fun a => (fun j => (a j).1, fun b x j => (a j).2 b x)
      invFun := fun a j => (a.1 j, fun b x => a.2 b x j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨h, fun _ => rfl⟩

theorem grid_class :
    Tensor.ofRaw (grid B ψ A) = Tensor.ofRaw B * ∏ b, Tensor.place (ψ b) (Tensor.ofRaw A) := by
  rw [grid, Tensor.times, packed_eq]
  rfl

theorem gridVal_class (n : ℕ) (u : Fin t → (A.power n).Index → K) :
    Tensor.ofRaw {(grid B ψ A).power n with val := gridVal B ψ A n u} =
      Tensor.ofRaw B ^ n * ∏ b, Tensor.place (ψ b) (Tensor.ofRaw {A.power n with val := u b}) := by
  obtain ⟨h, he⟩ := grid_relabel B ψ A n u
  rw [Tensor.eq_iff.mpr (same_of_val h he), Tensor.times, packed_eq, Tensor.power]
  rfl

end
end ZilberPink.Spectrum.Raw

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {τ κ : Type} {K : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Field K]
    {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ) (A : Raw κ K)

omit [Fintype τ] in
/-- The complementary selections give the whole power as soon
as the two arrays sum to the entries of the tile. -/
theorem gridSum_add (e z : A.Index → K) (hz : e+z = A.val) (n : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    gridSum B ψ A e z n P + gridSum B ψ A e z n (fun i => ¬P i) =
      ((grid B ψ A).power n).val := by
  classical
  rw [gridSum, gridSum, ← Finset.sum_add_distrib]
  have hv (v : Fin t → Fin (n+1)) :
      (if P (∑ b, (v b).val) then gridType B ψ A e z n v else 0) +
      (if ¬P (∑ b, (v b).val) then gridType B ψ A e z n v else 0) = gridType B ψ A e z n v := by
    by_cases h : P (∑ b, (v b).val) <;> simp [h]
  simp_rw [hv]
  funext x
  let y (b : Fin t) : (A.power n).Index := fun i j => (x (ψ b i) j).2 b ⟨i,rfl⟩
  have hy (b : Fin t) : ∑ v : Fin (n+1), typeSum A e z n v.val (y b) = (A.power n).val (y b) := by
    have he := congrFun (sum_typeSum A e z n) (y b)
    rw [hz] at he
    rw [Fin.sum_univ_eq_sum_range (fun i => typeSum A e z n i (y b))]
    simpa only [Finset.sum_apply] using he
  simp only [Finset.sum_apply, gridType, gridVal, ←Finset.mul_sum]
  change _ * (∑ v : Fin t → Fin (n+1), ∏ b, typeSum A e z n (v b).val (y b)) = _
  rw [← Fintype.prod_sum (fun b (v : Fin (n+1)) => typeSum A e z n v.val (y b))]
  simp_rw [hy]
  change (∏ j, B.val (fun i => (x i j).1)) * ∏ b, ∏ j, A.val (fun i => y b i j) =
    ∏ j, B.val (fun i => (x i j).1) * ∏ b, A.val (fun i => y b i j)
  rw [Finset.prod_mul_distrib, Finset.prod_comm]

end
end ZilberPink.Spectrum.Raw

/-!
## Selection independent of the partition

At each tile occurrence mark the second summand with an indeterminate.
The exponent records the total count, even across nonconsecutive blocks.
See the last paragraph of §A5 in OpenAI, *Adelic comparison for tensors
and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Raw
open Polynomial
open private split_prod from ZilberPink.Spectrum.Boundary.Types
noncomputable section
variable {K : Type*} [Field K]

private def pick (P : ℕ → Prop) [DecidablePred P] : Polynomial K →ₗ[K] K :=
  Polynomial.lsum (fun i => if P i then LinearMap.id else 0)

private theorem pick_apply (P : ℕ → Prop) [DecidablePred P] (x : K) (i : ℕ) :
    pick P (C x * X^i) = if P i then x else 0 := by
  rw [C_mul_X_pow_eq_monomial, pick, lsum_apply, sum_monomial_index]
  · split <;> rfl
  exact map_zero _

private theorem prod_series {ι : Type*} {D : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (D i)] (a : ∀ i, D i → K) (d : ∀ i, D i → ℕ) :
    (∏ i, ∑ j, C (a i j) * X^(d i j)) =
      ∑ v : ∀ i, D i, C (∏ i, a i (v i)) * X^(∑ i, d i (v i)) := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]

private theorem type_series {κ : Type} (A : Raw κ K) (e z : A.Index → K)
    (n : ℕ) (x : (A.power n).Index) :
    (∑ i : Fin (n+1), C (typeSum A e z n i.val x) * X^i.val) =
      ∏ j, (C (z (fun t => x t j)) * X + C (e (fun t => x t j))) := by
  let u j := z (fun t => x t j)
  let v j := e (fun t => x t j)
  have hi (i : ℕ) : C (typeSum A e z n i x) * X^i =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        (∏ j ∈ s, C (u j) * X) * ∏ j ∈ Finset.univ \ s, C (v j) := by
    rw [typeSum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [ite_apply]
    rw [split_prod n s u v, map_mul, map_prod, map_prod, Finset.prod_mul_distrib,
      Finset.prod_const, (Finset.mem_powersetCard.mp hs).2, mul_right_comm]
  have h (s : Finset (Fin n)) (_ : s ∈ Finset.univ.powerset) : s.card ∈ Finset.range (n+1) := by
    simpa using s.card_le_univ
  rw [Fin.sum_univ_eq_sum_range (fun i => C (typeSum A e z n i x) * X^i), Finset.prod_add]
  simp only [hi, Finset.powersetCard_eq_filter, Finset.sum_fiberwise_of_maps_to h, u, v]

variable {τ κ : Type} [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ) (A : Raw κ K) (e z : A.Index → K)

private def entrySeries (x : (grid B ψ A).Index) : Polynomial K :=
  C (B.val (fun i => (x i).1)) * ∏ b,
    let y := fun i => (x (ψ b i)).2 b ⟨i,rfl⟩
    C (z y) * X + C (e y)

private theorem grid_series (n : ℕ) (x : ((grid B ψ A).power n).Index) :
    (∑ v : Fin t → Fin (n+1), C (gridType B ψ A e z n v x) * X^(∑ b, (v b).val)) =
      ∏ j, entrySeries B ψ A e z (fun i => x i j) := by
  let u (b : Fin t) : (A.power n).Index := fun i j => (x (ψ b i) j).2 b ⟨i,rfl⟩
  let a := (B.power n).val (fun i j => (x i j).1)
  change (∑ v : Fin t → Fin (n+1),
    C (a * ∏ b, typeSum A e z n (v b).val (u b)) * X^(∑ b, (v b).val)) = _
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  rw [← prod_series (fun b (j : Fin (n+1)) => typeSum A e z n j.val (u b)) (fun _ j => j.val)]
  simp_rw [type_series]
  rw [Finset.prod_comm]
  unfold entrySeries
  rw [Finset.prod_mul_distrib, ← map_prod]
  rfl

/-- Selecting terms by the total count of second summands commutes
with subdivision into arbitrary blocks. -/
theorem gridSum_partition {n : ℕ} (S : Blocks n) (P : ℕ → Prop) [DecidablePred P]
    (x : ((grid B ψ A).power n).Index) :
    gridSum B ψ A e z n P x =
      ∑ v : ∀ j : Fin S.q, Fin t → Fin (S.length j+1),
        if P (∑ j, ∑ b, (v j b).val) then
          ∏ j, gridType B ψ A e z (S.length j) (v j) (fun i u => x i (S.pos ⟨j,u⟩))
        else 0 := by
  let y (j : Fin S.q) : ((grid B ψ A).power (S.length j)).Index := fun i u => x i (S.pos ⟨j,u⟩)
  have h : (∑ v : Fin t → Fin (n+1), C (gridType B ψ A e z n v x) * X^(∑ b, (v b).val)) =
      ∑ v : ∀ j : Fin S.q, Fin t → Fin (S.length j+1),
        C (∏ j, gridType B ψ A e z (S.length j) (v j) (y j)) * X^(∑ j, ∑ b, (v j b).val) := by
    rw [← prod_series (fun j v => gridType B ψ A e z (S.length j) v (y j)) (fun _ v => ∑ b, (v b).val)]
    simp_rw [grid_series]
    rw [← S.pos.prod_comp, Fintype.prod_sigma]
  have he := congrArg (pick P) h
  simp only [map_sum, pick_apply] at he
  simpa only [gridSum, Finset.sum_apply, ite_apply, Pi.zero_apply] using he

end
end ZilberPink.Spectrum.Raw

/-!
## The grid used for extraction and the closures used for simulation

The enumeration of the repeated tiles is arbitrary.
-/

namespace ZilberPink.Spectrum.TileFamily
open Tensor
noncomputable section
variable {ι τ κ β : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype β] [Field K]
  (S : TileFamily ι τ κ β K) {m t : ℕ} (E : (Fin m × β) ≃ Fin t)
  (C : Raw ι K) (J : ℕ)

def base (m : ℕ) : Raw τ K := (S.scaffold.power m).times (Raw.merge S.retained (C.power J))
def locations (i : Fin t) : κ → τ := S.hidden (E.symm i).2

def array : Raw τ K := Raw.grid (S.base C J m) (S.locations E) S.tile

omit [Fintype κ] [DecidableEq κ] [Fintype β] in
private theorem base_class :
    ofRaw (S.base C J m) = ofRaw S.scaffold^m * place S.retained (ofRaw C)^J := by
  rw [base, Tensor.times, Tensor.power, ← place_mk, Tensor.power]
  exact congrArg _ (map_pow (placement S.retained) (ofRaw C) J)

/-- This is the source of the blocked extraction. -/
theorem array_class : ofRaw (S.array E C J) = S.total^m * place S.retained (ofRaw C)^J := by
  rw [array, Raw.grid_class, base_class, total, mul_pow,
    ← E.prod_comp (fun b => place (S.locations E b) (ofRaw S.tile))]
  simp only [locations, Equiv.symm_apply_apply, Fintype.prod_prod_type, Finset.prod_const,
    Finset.card_fin]
  ac_rfl

/-- Contracting a full-grid type on the hidden sites produces a closure. -/
theorem closure_of_type (e z : S.tile.Index → K) (l : ℕ) (v : Fin t → Fin (l+1))
    (A : Tensor ι K)
    (h : place S.retained A ≤ ofRaw {(S.array E C J).power l with
      val := Raw.gridType (S.base C J m) (S.locations E) S.tile e z l v}) :
    S.Closure e z J m (ofRaw C) l (fun j x => (v (E (j,x))).val) A := by
  unfold Closure
  unfold array Raw.gridType at h
  rw [Raw.gridVal_class, base_class, mul_pow, ← pow_mul, ← pow_mul] at h
  have hp : place S.retained (ofRaw C ^ (J*l)) = place S.retained (ofRaw C) ^ (J*l) :=
    map_pow (placement S.retained) _ _
  rw [hp, Nat.mul_comm l m]
  change place S.retained A ≤ ofRaw S.scaffold^(m*l) * place S.retained (ofRaw C)^(J*l) *
    (∏ b, place (S.locations E b) (S.part e z l (v b).val)) at h
  rw [← E.prod_comp (fun b => place (S.locations E b) (S.part e z l (v b).val))] at h
  simp only [locations, Equiv.symm_apply_apply] at h
  rwa [mul_right_comm] at h

theorem weight_eq (α : ℚ) (l : ℕ) (v : Fin t → Fin (l+1)) :
    weight α l (fun j x => (v (E (j,x))).val) = (∑ b, (v b).val : ℕ) - (t:ℚ)*α*l := by
  rw [weight, ← Fintype.sum_prod_type (fun u => ((v (E u)).val:ℚ) - α*l),
    E.sum_comp (fun b => ((v b).val:ℚ)-α*l), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sum, mul_assoc]

/-- The threshold on the global count is the sign of the total
weight used by the exact simulation, for any block layout. -/
theorem sum_weight (α : ℚ) {n : ℕ} (P : Blocks n)
    (v : ∀ j, Fin t → Fin (P.length j+1)) :
    (∑ j, weight α (P.length j) (fun a b => (v j (E (a,b))).val)) =
      (∑ j, ∑ b, (v j b).val : ℕ) - (t:ℚ)*α*n := by
  have h : ∑ j, P.length j = n := by simpa using Fintype.card_congr P.pos
  simp_rw [weight_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, h]

omit [Nonempty ι] in
/-- The blocked comparison uses these very arrays, so the
expansion by types is available on the source of the block maps. -/
theorem extract_array [Nontrivial ι] [Nontrivial τ] [NumberField K]
    {p : spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)}
    {U : Set (spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop))}
    {W N M : ℝ} (s : BoundaryTest p U W N M) (hW : 0 < W) (hG : S.total ≠ 0)
    (e : (Fin s.m × β) ≃ Fin t) (D : Raw ι K) (hC : ofRaw C = s.C) (hD : ofRaw D = s.D)
    (lower : ∀ f : Tensor τ K →+* ℝ, MonotoneMap blocked f → ∀ g ∈ U,
      let w := width f (Finset.univ.image S.retained)
      0 < w → (∀ a, Real.log (f (place S.retained a)) = w * Real.log (g.val a)) →
      w * J * (N-1) ≤ W * Real.log (f S.total)) :
    (Raw.merge S.retained (D.power J)).Blocked (S.array e C J) := by
  have hp : place S.retained (ofRaw D ^ J) = place S.retained (ofRaw D) ^ J :=
    map_pow (placement S.retained) _ _
  apply blocked_mk.mp
  rw [array_class, ← place_mk, Tensor.power, hp, hC, hD]
  exact s.extract hW S.retained S.total hG J lower

end
end ZilberPink.Spectrum.TileFamily
