import ZilberPink.DyadicLieTangent

/-!
# Integral logarithmic parameters on an explicit disk

On the disk of absolute convergence the local exponential
has integral entries and respects addition of integer
multiples of a fixed time.
-/

namespace ZilberPink.RationalSeries

open Filter
open scoped Topology

variable {K L : Type*} [NontriviallyNormedField K] [CharZero K]
  [NontriviallyNormedField L] [CharZero L] {U : Set K} {V : Set L}

theorem Expands.scale {f : K → K} {a : ℕ → ℚ} (h : Expands U f a)
    (n : ℤ) (hu : ∀ t ∈ U, (n : K) * t ∈ U) :
    Expands U (fun t => f ((n : K) * t)) (fun j => (n : ℚ) ^ j * a j) := by
  intro t ht
  have he (j : ℕ) : t ^ j * (((n : ℚ) ^ j * a j : ℚ) : K) = ((n : K) * t)^j * (a j : K) := by
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,mul_pow]
    exact (mul_left_comm (t^j) ((n : K)^j) (a j : K)).trans (mul_assoc ..).symm
  simp_rw [he]
  exact h _ (hu t ht)

theorem Common.sum {ι : Type*} (s : Finset ι) {f : ι → K → K} {g : ι → L → L}
    (h : ∀ i, Common U V (f i) (g i)) :
    Common U V (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Common.const (U := U) (V := V) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Common.transfer_eq {f f' : K → K} {g g' : L → L}
    (h : Common U V f g) (k : Common U V f' g') (hu : U ∈ 𝓝 0) (he : ∀ t, f t = f' t) :
    ∀ t ∈ V, g t = g' t := by
  have hs := h.add ((Common.const (U := U) (V := V) (-1)).mul k)
  have hz := hs.transfer hu (Eventually.of_forall fun t => by simp [he])
  intro t ht
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] using hz t ht

end ZilberPink.RationalSeries

namespace ZilberPink.Coordinates.PadicLie

open Set Filter RationalSeries NormedSpace
open scoped Topology
noncomputable section

variable {r p : ℕ} [Fact p.Prime]

theorem scale_mem_disk (n : ℤ) (t : ℚ_[p]) (ht : t ∈ disk p) : (n : ℚ_[p]) * t ∈ disk p := by
  change ‖(n : ℚ_[p]) * t‖ * p < 1
  rw [norm_mul,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    (Padic.norm_int_le_one _)).trans_lt ht

theorem arc_add_int (X : Square r ℤ) {t : ℚ_[p]} (ht : t ∈ disk p) (m n : ℤ) :
    arc X (((m+n : ℤ) : ℚ_[p])*t) = arc X ((m : ℚ_[p])*t) * arc X ((n : ℚ_[p])*t) := by
  let Y := X.map (Int.castRingHom ℂ)
  let A := fun (m : ℤ) (z : ℂ) => exp (((m : ℂ)*z) • Y)
  let B := fun (m : ℤ) (z : ℚ_[p]) => arc X ((m : ℚ_[p])*z)
  have h (m : ℤ) (i j : Fin r) : Common univ (disk p) (fun z => A m z i j) (fun z => B m z i j) := by
    obtain ⟨a,h₁,h₂⟩ := common (p := p) X i j
    exact ⟨_,h₁.scale m (fun _ _ => mem_univ _),h₂.scale m (scale_mem_disk m)⟩
  have he (z : ℂ) : A (m+n) z = A m z * A n z := by
    unfold A
    rw [Int.cast_add,add_mul,add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left _).smul_right _)
  ext i j
  exact (h _ i j).transfer_eq (Common.sum Finset.univ (fun k => (h m i k).mul (h n k j))) univ_mem
    (fun z => congrFun (congrFun (he z) i) j) t ht

theorem arc_nat (X : Square r ℤ) {t : ℚ_[p]} (ht : t ∈ disk p) (n : ℕ) :
    arc X ((n : ℚ_[p])*t) = arc X t ^ n := by
  induction n with
  | zero => simp [arc_zero]
  | succ n ih =>
    have h := arc_add_int X ht n 1
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,one_mul,ih,Nat.cast_add,Nat.cast_one,pow_succ] using h

private theorem term_le_one (X : Square r ℤ) {t : ℚ_[p]} (ht : t ∈ disk p) (i j : Fin r) (n : ℕ) :
    ‖t ^ n * (coeff X i j n : ℚ_[p])‖ ≤ 1 := by
  have hn : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hb : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ) ^ n := by
    rw [norm_inv,Padic.norm_eq_zpow_neg_valuation hn,Padic.valuation_natCast,zpow_neg,inv_inv,zpow_natCast]
    exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (padicValNat_factorial_le p n)
  apply le_trans _ (show (‖t‖*p)^n ≤ 1 from pow_le_one₀ (by positivity) (le_of_lt ht))
  rw [coeff,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,div_eq_mul_inv,norm_mul,norm_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans hb

theorem arc_integral (X : Square r ℤ) {t : ℚ_[p]} (ht : t ∈ disk p) (i j : Fin r) :
    ‖arc X t i j‖ ≤ 1 := by
  let f := fun n => t ^ n * (coeff X i j n : ℚ_[p])
  have h (n : ℕ) : ‖∑ k ∈ Finset.range n, f k‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (Padic.nonarchimedean _ _).trans (max_le ih (term_le_one X ht i j n))
  exact le_of_tendsto (((expands_arc X i j) t ht).1.tendsto_sum_nat.norm) (Eventually.of_forall h)

theorem arc_mem {G : Set (Mat r)} (hG : RationalGroup G) {X : Square r ℤ}
    (hx : X.map (Int.castRingHom ℂ) ∈ lieSpace hG) {t : ℚ_[p]} (ht : t ∈ disk p) :
    ∃ g : group hG p, inField g.val = arc X t := by
  let A (n : ℤ) : Square r ℤ_[p] := fun i j =>
    ⟨arc X ((n:ℚ_[p])*t) i j,arc_integral _ (scale_mem_disk n t ht) i j⟩
  let f := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := Fin r)
  have hf : Function.Injective f := by
    intro B C he
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun he i) j)
  have hA (n : ℤ) : f (A n) = arc X ((n:ℚ_[p])*t) := rfl
  have hu : A 1 * A (-1) = 1 := by
    apply hf
    rw [map_mul,hA,hA,← arc_add_int X ht,map_one,add_neg_cancel,Int.cast_zero,zero_mul,arc_zero]
  let g : IntegralUnit r p := ⟨A 1,A (-1),hu,mul_eq_one_comm.mp hu⟩
  have hg : inField g = arc X t := by
    change f (A 1) = _
    rw [hA,Int.cast_one,one_mul]
  refine ⟨⟨g,?_⟩,hg⟩
  change inField g ∈ RationalLocus.points ℚ_[p] G
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.map inField (isUnit_iff_exists_inv.mpr ⟨g⁻¹,by simp⟩))).ne_zero,?_⟩
  intro q hq
  rw [hg]
  let F := fun z : ℂ => DyadicOrbit.MatrixRows.coordinates (exp (z • X.map (Int.castRingHom ℂ)))
  let T := fun u : ℚ_[p] => DyadicOrbit.MatrixRows.coordinates (arc X u)
  have he := Common.polynomial (F := F) (G := T) (fun ij => common X ij.1 ij.2) q
  exact he.transfer univ_mem (Eventually.of_forall fun z => hq _ (hG.exp_smul_mem hx z)) t ht

theorem four_mem_disk : (4 : ℚ_[2]) ∈ disk 2 := by
  have h : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p
  change ‖(4 : ℚ_[2])‖ * 2 < 1
  rw [show (4 : ℚ_[2]) = 2 * 2 by norm_num,norm_mul,h]
  norm_num

end
end ZilberPink.Coordinates.PadicLie
