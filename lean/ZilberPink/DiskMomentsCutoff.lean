import ZilberPink.DiskMomentsEffective
import ZilberPink.DiskObstructionGaussian
import Mathlib.Topology.UrysohnsLemma

/-!
# A cutoff away from a prescribed algebraic hypersurface
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Metric
variable {n : ℕ}

def sym (f : Vec n → ℝ) (z : Vec n) := (f z + f (star z))/2

theorem sym_mem {f : Vec n → ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 1) (z : Vec n) : sym f z ∈ Set.Icc 0 1 := by
  unfold sym
  constructor <;> linarith [(hf z).1,(hf z).2,(hf (star z)).1,(hf (star z)).2]

def principal (q : ZPoly n) : Set (Vec n) := {z | MvPolynomial.eval z (cast n q) ≠ 0}

theorem principal_open (q : ZPoly n) : IsOpen (principal q) :=
  isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

structure Cutoff (U : Set (Vec n)) where
  f : C(Vec n,ℝ)
  compact : IsCompact (tsupport f)
  support : tsupport f ⊆ U
  bound : ∀ z, f z ∈ Set.Icc 0 1

theorem Cutoff.mem {U : Set (Vec n)} (C : Cutoff U) {z : Vec n} (h : C.f z ≠ 0) : z ∈ U :=
  C.support (subset_closure h)

theorem exists_cutoff (q : ZPoly n) (L : ℝ) {t : Vec n} {s r : ℝ} (hs : 0 ≤ s) (hr : s < r) :
    ∃ C : Cutoff (ball t r ∩ principal q), ∀ z ∈ box t s, Real.exp (-L) ≤ ‖MvPolynomial.eval z (cast n q)‖ →
      C.f z = 1 := by
  let K := box t s ∩ {z | Real.exp (-L) ≤ ‖MvPolynomial.eval z (cast n q)‖}
  have hc : IsCompact K := by
    unfold K
    rw [box_eq_closedBall hs]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (MvPolynomial.continuous_eval _).norm)
  have hi : K ⊆ ball t r ∩ principal q := by
    rintro z ⟨hz,hq⟩
    rw [box_eq_closedBall hs] at hz
    exact ⟨closedBall_subset_ball hr hz,norm_pos_iff.mp ((Real.exp_pos _).trans_le hq)⟩
  obtain ⟨f,hf,hc,hu,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc
    (isOpen_ball.inter (principal_open q)) hi
  exact ⟨⟨f,hc,hu,hb⟩,fun _ hz hq => hf ⟨hz,hq⟩⟩

theorem fs_bound (z : Vec n) (i : Fin n) : ‖z i‖ ≤ Real.exp (fs z/2) := by
  have hh : ‖z i‖^2 ≤ 1 + ∑ i, ‖z i‖^2 :=
    (Finset.single_le_sum (f:=fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he : (Real.exp (fs z/2))^2 = 1 + ∑ i, ‖z i‖^2 := by
    rw [pow_two,← Real.exp_add,add_halves,fs,Real.exp_log (by positivity)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp (hh.trans_eq he.symm)

theorem exists_uniform_bound (q : ZPoly n) (hq : q ≠ 0) :
    ∃ l : ℕ, 0 < l ∧ q.totalDegree ≤ l ∧ ∀ z, ‖MvPolynomial.eval z (cast n q)‖ ≤ Real.exp (l*(fs z/2+1)) := by
  let m := q.totalDegree+1
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hh := height_nonneg hq
  obtain ⟨l,hl⟩ := exists_nat_gt ((m:ℝ)*(n + height q + 1))
  have hl' : (m:ℝ) ≤ l := (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans hl.le
  have hm' : m ≤ l := Nat.cast_le.mp hl'
  refine ⟨l,by omega,by omega,fun z => ?_⟩
  have hc (e : Fin n →₀ ℕ) : ‖(cast n q).coeff e‖ ≤ Real.exp ((m:ℝ)*height q) :=
    (coeff_le_size _ e).trans ((height_iff hq).mp (le_mul_of_one_le_left hh hm))
  have hb : 0 ≤ fs z/2 := by linarith [fs_nonneg z]
  have hd : (cast n q).totalDegree ≤ m := (cast_degree q).le.trans (Nat.le_succ _)
  refine (size_from_coeff hb hd hc (fs_bound z)).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_right hl' hb]

end
end ZilberPink.Precision.DiskMoments
