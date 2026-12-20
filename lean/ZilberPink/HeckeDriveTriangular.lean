import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.Irrational
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Approximating upper triangular maps with a prescribed determinant

In coordinates for the fractional map x ↦ v + ux / (1 + wx),
the integer matrix with rows (a, ab − n), (1, b) has
parameters (n/b², a − n/b, 1/b). At an irrational limiting
slope, bounded integral shifts of both a and b have dense
limiting translations.
-/

namespace ZilberPink.Legendre.HeckeDrive

open Set Filter Function
open scoped Topology
noncomputable section

abbrev Param := ℝ × ℝ × ℝ

def pivot (n : ℕ) (a b : ℤ) : Param := ((n:ℝ)/(b:ℝ)^2,(a:ℝ) - (n:ℝ)/b,(b:ℝ)⁻¹)

private theorem offset_dense {u : ℝ} (hu : Irrational u) : Dense {t : ℝ | ∃ i j : ℤ, t = i + j*u} := by
  have hd : Dense (AddSubgroup.closure {u,1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hu)
  apply hd.mono
  let H : AddSubgroup ℝ :=
    { carrier := {t : ℝ | ∃ i j : ℤ, t = i + j*u}
      zero_mem' := ⟨0,0,by simp⟩
      add_mem' := by
        rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
        exact ⟨i+k,j+l,by push_cast;ring⟩
      neg_mem' := by rintro _ ⟨i,j,rfl⟩;exact ⟨-i,-j,by push_cast;ring⟩ }
  change AddSubgroup.closure {u,1} ≤ H
  exact (AddSubgroup.closure_le _).mpr (pair_subset_iff.mpr ⟨⟨0,1,by simp⟩,⟨1,0,by simp⟩⟩)

private theorem triangular_irrational {N : Set ℕ} (hN : N.Infinite) (K : Set Param) (hK : IsClosed K)
    (hp : ∀ n ∈ N, 0 < n → ∀ a b : ℤ, b ≠ 0 → pivot n a b ∈ K)
    {u : ℝ} (hu : 0 < u) (hir : Irrational u) (v : ℝ) : (u,v,0) ∈ K := by
  have hn (k : ℕ) : ∃ n ∈ N, k < n := by
    by_contra! hh
    exact hN ((finite_Iic k).subset hh)
  choose n hn hlarge using hn
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  let l : Filter ℕ := I
  have hnat : Tendsto n l atTop := (tendsto_atTop_mono' _ (.of_forall fun k => (hlarge k).le) tendsto_id).mono_left (Ultrafilter.of_le _)
  let s := fun k => Real.sqrt (n k)
  have hs : Tendsto s l atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hnat)
  have hs' (k) : s k ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hlarge k)))).ne'
  let r := (Real.sqrt u)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hr' : r * r = u⁻¹ := by rw [←pow_two,show r = (Real.sqrt u)⁻¹ from rfl,inv_pow,Real.sq_sqrt hu.le]
  let b : ℕ → ℤ := fun k => ⌊r * s k⌋₊
  have hb : Tendsto (fun k => (b k:ℝ) / s k) l (𝓝 r) := by
    simpa only [b,Int.cast_natCast,comp_def] using (tendsto_nat_floor_mul_div_atTop hr.le).comp hs
  have hj (j : ℤ) : Tendsto (fun k => ((b k + j:ℤ):ℝ) / s k) l (𝓝 r) := by
    simpa only [Int.cast_add,add_div,add_zero] using hb.add (tendsto_const_nhds.div_atTop hs : Tendsto (fun k => (j:ℝ) / s k) l (𝓝 0))
  have hne (j : ℤ) : ∀ᶠ k in l, b k + j ≠ 0 := by
    filter_upwards [(hj j).eventually_ne hr.ne'] with k hk he
    exact hk (by rw [he,Int.cast_zero,zero_div])
  have ht (i j : ℤ) : Tendsto (fun k => (n k:ℝ) / (((b k+i:ℤ):ℝ) * ((b k+j:ℤ):ℝ))) l (𝓝 u) := by
    have he := ((hj i).mul (hj j)).inv₀ (mul_ne_zero hr.ne' hr.ne')
    rw [hr',inv_inv] at he
    refine he.congr' (.of_forall fun k => ?_)
    rw [div_mul_div_comm,inv_div,←pow_two,Real.sq_sqrt (Nat.cast_nonneg _)]
  let a := fun k => ⌊(n k:ℝ) / (b k:ℝ)⌋
  let c := fun k => (a k:ℝ) - (n k:ℝ) / (b k:ℝ)
  have hc : ∀ᶠ k in l, c k ∈ Icc (-1) 0 := .of_forall fun k =>
    ⟨by dsimp [c,a]; linarith [Int.lt_floor_add_one ((n k:ℝ)/(b k:ℝ))],sub_nonpos.mpr (Int.floor_le _)⟩
  obtain ⟨t,_,hc'⟩ := isCompact_Icc.ultrafilter_le_nhds (I.map c) (le_principal_iff.mpr hc)
  change Tendsto c l (𝓝 t) at hc'
  have hi (i j : ℤ) : (u,t+((i:ℝ)+j*u),0) ∈ K := by
    have h₁ : Tendsto (fun k => (n k:ℝ) / ((b k+j:ℤ):ℝ)^2) l (𝓝 u) := by simpa only [pow_two] using ht j j
    have h₂ : Tendsto (fun k => ((a k+i:ℤ):ℝ) - (n k:ℝ)/((b k+j:ℤ):ℝ)) l (𝓝 (t+((i:ℝ)+j*u))) := by
      refine (hc'.add (tendsto_const_nhds.add (tendsto_const_nhds.mul (ht 0 j)))).congr' ?_
      filter_upwards [hne 0,hne j] with k h₀ h'
      rw [add_zero] at h₀
      have hh : (b k:ℝ) + j ≠ 0 := by exact_mod_cast h'
      have h₀' : (b k:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h₀
      dsimp only [c]
      simp only [add_zero,Int.cast_add]
      field_simp
      ring
    have h₃ : Tendsto (fun k => (((b k+j:ℤ):ℝ))⁻¹) l (𝓝 0) := by
      have he := (tendsto_inv_atTop_zero.comp hs).div (hj j) hr.ne'
      rw [zero_div] at he
      refine he.congr' (.of_forall fun k => ?_)
      change (s k)⁻¹ / (((b k+j:ℤ):ℝ) / s k) = _
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,←mul_assoc,inv_mul_cancel₀ (hs' k),one_mul]
    exact hK.mem_of_tendsto (h₁.prodMk_nhds (h₂.prodMk_nhds h₃))
      ((hne j).mono fun k hk => hp _ (hn k) ((Nat.zero_le _).trans_lt (hlarge k)) _ _ hk)
  have hl : IsClosed {x : ℝ | (u,t+x,0) ∈ K} := hK.preimage (by fun_prop)
  have hh := closure_minimal (show {x : ℝ | ∃ i j : ℤ, x = i + j*u} ⊆ _ from by
    rintro _ ⟨i,j,rfl⟩;exact hi i j) hl (offset_dense hir (v-t))
  simpa using hh

theorem triangular_mem {N : Set ℕ} (hN : N.Infinite) (K : Set Param) (hK : IsClosed K)
    (hp : ∀ n ∈ N, 0 < n → ∀ a b : ℤ, b ≠ 0 → pivot n a b ∈ K)
    {u : ℝ} (hu : 0 < u) (v : ℝ) : (u,v,0) ∈ K := by
  have hl : IsClosed {x : ℝ | x ≤ 0 ∨ (x,v,0) ∈ K} := isClosed_Iic.union (hK.preimage (by fun_prop))
  have he : {x : ℝ | Irrational x} ⊆ {x : ℝ | x ≤ 0 ∨ (x,v,0) ∈ K} :=
    fun x hx => (le_or_gt x 0).imp_right fun h => triangular_irrational hN K hK hp h hx v
  exact (closure_minimal he hl (dense_irrational u)).resolve_left hu.not_ge

end
end ZilberPink.Legendre.HeckeDrive
