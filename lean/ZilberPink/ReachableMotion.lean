import ZilberPink.ReachableCenter
import ZilberPink.ReachableSample

/-!
# Projecting a reachable neighborhood of a regular point
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}
namespace MaximalSystem
open Metric Set

theorem FineSheet.joins {N : MaximalSystem L u x} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    (F : N.FineSheet a j R) {T : Set (Vec n)} (h : MapsTo F.lift (ball (x a ∘ j) R) T)
    {v} (hv : v ∈ ball (x a ∘ j) R) : JoinedIn T (x a) (F.lift v) := by
  have h₀ := mem_ball_self (x:=x a ∘ j) F.pos
  have hp := ((convex_ball _ _).isPathConnected ⟨_,h₀⟩).joinedIn _ h₀ _ hv
  have hh := (hp.map_continuousOn F.analytic.continuousOn).mono h.image_subset
  rwa [F.center] at hh

variable (N : MaximalSystem L u x) (a : ℕ)

def regularTests (P : Finset (JetRing (n+n))) := insert (normTest (jac (N.p a)).det) P

def region (P : Finset (JetRing (n+n))) :=
  regularRegion N.s (N.p a) (positive P) ∩ PrimeChart.locus (N.prime a)

theorem region_iff (h : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0) (P : Finset (JetRing (n+n))) (w : Vec n) :
    w ∈ N.region a P ↔ w ∈ positive (N.regularTests a P) ∧ w ∈ PrimeChart.locus (N.prime a) := by
  have he : 0 < (eval (pair w) (normTest (jac (N.p a)).det)).re ↔ (atPoint (N.p a) w).det ≠ 0 := by
    rw [normTest_eval,RingHom.map_det,sq_pos_iff,norm_ne_zero_iff]
    rfl
  constructor
  · rintro ⟨⟨hw,hd,_⟩,hl⟩
    exact ⟨fun p hp => (Finset.mem_insert.mp hp).elim (fun hp => hp.symm ▸ he.mpr hd) (hw p),hl⟩
  rintro ⟨hw,hl⟩
  exact ⟨⟨fun p hp => hw p (Finset.mem_insert_of_mem hp),he.mp (hw _ (Finset.mem_insert_self ..)),
    fun i hi => hl _ ((N.chart a).row_mem h hi)⟩,hl⟩

def reached (P : Finset (JetRing (n+n))) (R : ℝ) : Set (Vec n) :=
  {w | JoinedIn (N.region a P) (x a) w ∧ closedBall w R ⊆ positive (N.regularTests a P)}

theorem reached_projection (hu : Tendsto u (L : Filter ℕ) atTop) {P : Finset (JetRing (n+n))} {y : Vec n}
    (hy : JoinedIn (N.region a P) (x a) y) {R : ℝ} (hr : 0 < R)
    (hb : ∀ w ∈ ball y (32*((1+dimension N.s)*R)), w ∈ positive (N.regularTests a P) ∧
      (1+dimension N.s)*‖fderiv ℂ (normalized (N.p a) y) w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤ 1/2) :
    ∃ j : Fin (dimension N.s) ↪ Fin n,
      ball (y ∘ j) R ⊆ (fun w : Vec n => w ∘ j) '' (N.reached a P (3*R) ∩ PrimeChart.locus (N.prime a)) := by
  have hx := hy.source_mem.1.2.2
  have hd := hy.target_mem.1.2.1
  let M := N.atIndex hu a y hd
  have hs : M.s = N.s := rfl
  have hp : M.p a = N.p a := rfl
  have he : M.prime a = N.prime a := N.atIndex_prime hu hd hx hy.target_mem.2
  let z := Function.update x a y
  have hz : z a = y := Function.update_self ..
  obtain ⟨j,⟨T⟩⟩ := M.exists_tangentLift a
  obtain ⟨F⟩ := T.exists_fineSheet hr (by simpa only [Function.update_self,hs,hp] using hy.target_mem.1.2.2) (by
    intro w hw
    unfold delta
    rw [fderiv_sub_const,Function.update_self,hp,hs]
    exact (hb w (by simpa only [Function.update_self,hs] using hw)).2)
  have hm : MapsTo F.lift (ball (z a ∘ j) R) (N.region a P) := by
    intro t ht
    apply (N.region_iff a hx P _).mpr
    have hh := F.mem_locus ht
    rw [he] at hh
    exact ⟨(hb _ (by simpa only [Function.update_self,hs] using F.lift_mem ht)).1,hh⟩
  refine ⟨j,fun t ht => ?_⟩
  have hv : t ∈ ball (z a ∘ j) R := by rw [hz]; exact ht
  have hj := F.joins hm hv
  rw [Function.update_self] at hj
  refine ⟨F.lift t,⟨⟨hy.trans hj,?_⟩,(hm hv).2⟩,F.projects _ hv⟩
  intro w hw
  have hh := F.displacement hv
  rw [Function.update_self,hs] at hh
  apply (hb w ?_).1
  rw [mem_ball]
  refine (dist_triangle w (F.lift t) y).trans_lt ?_
  nlinarith only [mem_closedBall.mp hw,hh,hr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (dimension N.s)) hr.le]

end MaximalSystem
end
end ZilberPink.Precision.Locus
