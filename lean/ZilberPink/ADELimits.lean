import ZilberPink.ADEMatrix
import ZilberPink.ADEEntries

/-!
# Polynomial bounds for matching isometries and transported logarithms
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter HodgeMinors Matrix Module
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {x : α → ℝ} {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {E F : GradedEnd w a} {t s : α → ℂ} {e : α → RationalChange r}

theorem moderate_of_entry (hx : Tendsto x l atTop) {T : α → Mat r}
    (h : ∀ i, Moderate l x (fun b => E.entry F i (T b))) : ModerateM l x T := by
  intro i j
  have he (b : α) : T b i j = ∑ u, E.D.B.repr (Pi.single j 1) u *
      ∑ v, E.entry F (v,u) (T b) * F.D.B v i := by
    have hu := congrFun (congrArg (T b).mulVec (E.D.B.sum_repr (Pi.single j 1))) i
    simp only [mulVec_sum,mulVec_smul,mulVec_single_one,col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hu
    rw [← hu]
    refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
    have hv := congrFun (F.D.B.sum_repr ((T b).mulVec (E.D.B u))) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
    exact hv.symm
  simp_rw [he]
  refine Moderate.sum hx _ fun u => (Moderate.const hx _).mul (Moderate.sum hx _ fun v => ?_)
  exact (h (v,u)).mul (Moderate.const hx _)

theorem Match.moderate (h : E.Match F l t s e) {c : ℝ} (hr : Tendsto (fun b => y (t b)/y (s b)) l (𝓝 c)) :
    ModerateM l (fun b => y (s b)) (fun b => (e b).l) ∧ ModerateM l (fun b => y (s b)) (fun b => (e b).v) := by
  obtain ⟨C,_,hb⟩ := h.entry_bounds
  have hx := y_large h.left
  have hy := y_large h.right
  have ht (i) := (Moderate.height_power hx i).transfer hx hr
  have hs (i) := Moderate.height_power hy i
  constructor
  · refine moderate_of_entry (E := E) (F := F) hy fun i => Moderate.of_sq hy ?_ (hb.mono fun _ h => h.1 i)
    simp only [Complex.ofReal_mul]
    exact ((Moderate.const hy C).mul (ht _)).mul (hs _)
  refine moderate_of_entry (E := F) (F := E) hy fun i => Moderate.of_sq hy ?_ (hb.mono fun _ h => h.2 i)
  simp only [Complex.ofReal_mul]
  exact ((Moderate.const hy C).mul (hs _)).mul (ht _)

theorem Match.moderate_return (h : E.Match F l t s e) :
    ModerateM l (fun b => y (t b)) (fun b => F.R (e b)) := by
  obtain ⟨C,_,hb⟩ := h.return_bounds
  have hx := y_large h.left
  have ht := Moderate.of_tendsto hx ((Complex.continuous_ofReal.tendsto 0).comp
    (neg_limit (y_large h.right) (show (-2:ℤ) < 0 by norm_num)))
  refine moderate_of_entry (E := E) (F := E) hx fun i => Moderate.of_sq hx ?_ (hb.mono fun _ h => h i)
  simp only [Complex.ofReal_mul]
  exact ((Moderate.const hx C).mul (Moderate.height_power hx _)).mul ht

theorem moderate_phase (E : GradedEnd w a) (ht : Tendsto t l (𝓝[≠] 0)) :
    ModerateM l (fun b => y (t b)) (fun b => phase E.N (logCoord (t b))) ∧
      ModerateM l (fun b => y (t b)) (fun b => phase E.N (-logCoord (t b))) := by
  have hx := y_large ht
  have hm := Moderate.log ht
  have hs : Moderate l (fun b => y (t b)) (fun b => -logCoord (t b)) :=
    hm.smaller (Eventually.of_forall fun _ => (norm_neg _).le)
  exact ⟨ModerateM.phase hx E.nilp hm,ModerateM.phase hx E.nilp hs⟩

end ZilberPink.Coordinates.SplitLimit.GradedEnd
