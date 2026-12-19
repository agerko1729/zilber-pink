import ZilberPink.MovingSamplesSystem
import ZilberPink.AAZRing
import ZilberPink.ZLProject

/-!
# Polynomial horizontal rows by clearing one denominator
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

namespace AffineSystem

variable {W G} (D : W.AffineSystem m) (idx : Fin n ↪ Fin m)

def padded (m : ℕ) : Fin (m+1) → JetRing m := Fin.cons 1 MvPolynomial.X

private theorem eval_padded (z : Vec m) (l : Fin (m+1)) :
    eval z (padded m l) = (Fin.cons 1 z : Vec (m+1)) l := by
  refine Fin.cases ?_ (fun j => ?_) l <;> simp [padded]

def rows (a : ℕ) : Matrix (Fin m) (Fin m) (JetRing m) := fun i k =>
  (if k = i then rename idx (D.q a) else 0) -
  ∑ l, if k = idx l.2 then rename idx (D.C a i l) * padded m l.1 else 0

theorem low_rows (hu : Tendsto u (L : Filter ℕ) atTop) : LowMatrix L u (D.rows idx) := by
  have he (l : Fin (m+1)) : LowHeight L u (fun _ => padded m l) := by
    refine Fin.cases ?_ (fun j => ?_) l
    · exact lowHeight_one hu
    exact lowHeight_X hu j
  apply lowMatrix_of_entries hu
  intro i k
  have hq : LowHeight L u (fun a => if k = i then rename idx (D.q a) else 0) := by
    split
    · exact D.low_q.rename idx
    exact lowHeight_zero hu
  have hC (l : Fin (m+1) × Fin n) : LowHeight L u
      (fun a => if k = idx l.2 then rename idx (D.C a i l) * padded m l.1 else 0) := by
    split
    · exact ((D.low_C i l).rename idx).mul (he _) hu
    exact lowHeight_zero hu
  exact hq.sub (LowHeight.sum Finset.univ hC hu) hu

theorem eval_rows (a : ℕ) (z v : Vec m) (i : Fin m) :
    ((D.rows idx a).map (eval z)).mulVec v i =
      eval (z ∘ idx) (D.q a) * v i -
      ∑ l, eval (z ∘ idx) (D.C a i l) * (Fin.cons 1 z : Vec (m+1)) l.1 * v (idx l.2) := by
  change (∑ k, eval z (D.rows idx a i k) * v k) = _
  simp only [rows,map_sub,map_sum,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [apply_ite (eval z),map_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,map_mul,eval_rename,eval_padded]

theorem horizontal (hG : D.Solves G)
    (hp : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, G a t ∘ idx = M.chart j (W.f a t)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, ∀ v,
      ((D.rows idx a).map (eval (G a t))).mulVec (fderiv ℂ (G a) t v) = 0 := by
  filter_upwards [hp,hG] with a hp hg t ht v
  let p : Vec m →L[ℂ] Vec n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (idx i)
  have he : p ∘ G a =ᶠ[𝓝 t] M.chart j ∘ W.f a :=
    (Metric.isOpen_ball.eventually_mem ht).mono fun w hw => hp w hw
  have hh : fderiv ℂ (M.chart j ∘ W.f a) t v = fderiv ℂ (G a) t v ∘ idx := by
    rw [← he.fderiv_eq,fderiv_comp _ p.differentiableAt (hg _ ht).1.differentiableAt,p.fderiv]
    rfl
  ext i
  rw [eval_rows,hp _ ht]
  apply sub_eq_zero.mpr
  have hv := (hg _ ht).2 v i
  rw [hh] at hv
  exact hv

end AffineSystem
end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
