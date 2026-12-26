import ZilberPink.Spectrum.Products.Permutation
import ZilberPink.Spectrum.Products.Spaces

/-!
# Relative calls under a change of row and column labels

The output permutation must be the same for both operands.
Input labels and equation labels may be permuted independently.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Filter
noncomputable section

namespace WireCatalogue
variable (P : Data) (X Y : WireCatalogue P.κ) {V W : Type} [Fintype V] [Fintype W]
    (A : System X.X V) (B : System Y.X W) (p : V ≃ W)

theorem rearrange_scale (h : Rearrange p ((X.data P).assignment A) ((Y.data P).assignment B)) (t : ℝ) :
    Rearrange p ((X.data P).assignment (A.scale t)) ((Y.data P).assignment (B.scale t)) := by
  obtain ⟨e,f,h⟩ := h
  refine ⟨e,f,?_⟩
  ext r x
  change (X.data P).assignment (A.scale t) r x =
    (Y.data P).assignment (B.scale t) ((e.sumCongr p) r) ((Equiv.piCongrRight f) x)
  erw [Data.assignment_scale_apply,Data.assignment_scale_apply,h]
  cases r <;> rfl

end WireCatalogue

namespace Small
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)}
  {T S : Small M} {R : ℝ} {hr : 0 < R}
  (p : ∀ a, T.V a ≃ S.V a)
  (A A' : T.families hr) (B B' : S.families hr)

def aligned := ∀ a, Rearrange (p a) (((T.scale hr).P a).assignment (A.sys a))
  (((S.scale hr).P a).assignment (B.sys a))

theorem aligned_shift (h : aligned p A B) (r : ℝ) : aligned p (A.shift r) (B.shift r) :=
  fun a => (T.catalogue a).rearrange_scale (M.P a) (S.catalogue a) _ _ _ (h a) (r/(M.P a).τ)

theorem aligned_gap (h : aligned p A B) (h' : aligned p A' B') :
    (T.calculus hr).gap A A' = (S.calculus hr).gap B B' := by
  change (A.join A').value - A'.value = (B.join B').value - B'.value
  unfold Family.value
  rw [←map_sub,←map_sub]
  refine congrArg (Asymptotic.mk (L : Filter α)) (funext fun a => ?_)
  simp only [Pi.sub_apply,Family.original,Family.join,←sub_div]
  rw [Fintype.card_congr (p a)]
  rw [Data.original_join,Data.original_join]
  exact congrArg (· / (S.scale hr).s a) ((M.P a).rearrange_gap (h a) (h' a))

theorem aligned_call (h : aligned p A B) (h' : aligned p A' B') (t : ℝ) :
    (T.shifted hr).call ((T.calculus hr).point A) ((T.calculus hr).point A') t =
      (S.shifted hr).call ((S.calculus hr).point B) ((S.calculus hr).point B') t := by
  change ((T.scale hr).shifted T.V hr _).call _ _ t = ((S.scale hr).shifted S.V hr _).call _ _ t
  erw [Scales.call_point,Scales.call_point]
  exact aligned_gap p _ _ _ _ h' (aligned_shift p A B h (R*t))

end Small
end
end ZilberPink.Spectrum.Presentation

/-!
## Permuting factors preserves all relative calls
-/

namespace ZilberPink.Spectrum.Presentation.Small
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)}
    (T S U : Small M) {R : ℝ} (hr : 0 < R)

theorem tensor_point (A : T.families hr) (B : S.families hr) :
    (T.tensor S hr).map ((T.calculus hr).point A) ((S.calculus hr).point B) =
      ((T.mul S).calculus hr).point (combine A B .minimal) :=
  product_point A B .minimal

theorem tensor_triple (A : T.families hr) (B : S.families hr) (C : U.families hr) :
    (T.tensor (S.mul U) hr).map ((T.calculus hr).point A)
      ((S.tensor U hr).map ((S.calculus hr).point B) ((U.calculus hr).point C)) =
      ((T.mul (S.mul U)).calculus hr).point (combine A (combine B C .minimal) .minimal) :=
  (congrArg ((T.tensor (S.mul U) hr).map _) (S.tensor_point U hr B C)).trans
    (T.tensor_point (S.mul U) hr A _)

variable (x x' : (T.calculus hr).Space) (y y' : (S.calculus hr).Space)
    (z z' : (U.calculus hr).Space) (t : ℝ)

theorem call_swap :
    ((S.mul T).shifted hr).call ((S.tensor T hr).map y x) ((S.tensor T hr).map y' x') t =
      ((T.mul S).shifted hr).call ((T.tensor S hr).map x y) ((T.tensor S hr).map x' y') t := by
  obtain ⟨A,rfl⟩ := (T.calculus hr).point_surjective x
  obtain ⟨A',rfl⟩ := (T.calculus hr).point_surjective x'
  obtain ⟨B,rfl⟩ := (S.calculus hr).point_surjective y
  obtain ⟨B',rfl⟩ := (S.calculus hr).point_surjective y'
  simp only [tensor_point]
  symm
  exact aligned_call (fun i => Equiv.prodComm (T.V i) (S.V i)) _ _ _ _
    (fun i => (T.catalogue i).minimal_swap (M.P i) (S.catalogue i) (A.sys i) (B.sys i))
    (fun i => (T.catalogue i).minimal_swap (M.P i) (S.catalogue i) (A'.sys i) (B'.sys i)) t

theorem call_exchange :
    ((S.mul (T.mul U)).shifted hr).call
      ((S.tensor (T.mul U) hr).map y ((T.tensor U hr).map x z))
      ((S.tensor (T.mul U) hr).map y' ((T.tensor U hr).map x' z')) t =
    ((T.mul (S.mul U)).shifted hr).call
      ((T.tensor (S.mul U) hr).map x ((S.tensor U hr).map y z))
      ((T.tensor (S.mul U) hr).map x' ((S.tensor U hr).map y' z')) t := by
  obtain ⟨A,rfl⟩ := (T.calculus hr).point_surjective x
  obtain ⟨A',rfl⟩ := (T.calculus hr).point_surjective x'
  obtain ⟨B,rfl⟩ := (S.calculus hr).point_surjective y
  obtain ⟨B',rfl⟩ := (S.calculus hr).point_surjective y'
  obtain ⟨C,rfl⟩ := (U.calculus hr).point_surjective z
  obtain ⟨C',rfl⟩ := (U.calculus hr).point_surjective z'
  rw [tensor_triple,tensor_triple,tensor_triple,tensor_triple]
  symm
  exact aligned_call (fun i => WireCatalogue.exchange (T.V i) (S.V i) (U.V i)) _ _ _ _
    (fun i => (T.catalogue i).minimal_exchange (M.P i) (S.catalogue i) (U.catalogue i) (A.sys i) (B.sys i) (C.sys i))
    (fun i => (T.catalogue i).minimal_exchange (M.P i) (S.catalogue i) (U.catalogue i) (A'.sys i) (B'.sys i) (C'.sys i)) t

theorem call_cycle :
    ((U.mul (T.mul S)).shifted hr).call
      ((U.tensor (T.mul S) hr).map z ((T.tensor S hr).map x y))
      ((U.tensor (T.mul S) hr).map z' ((T.tensor S hr).map x' y')) t =
    ((T.mul (S.mul U)).shifted hr).call
      ((T.tensor (S.mul U) hr).map x ((S.tensor U hr).map y z))
      ((T.tensor (S.mul U) hr).map x' ((S.tensor U hr).map y' z')) t := by
  obtain ⟨A,rfl⟩ := (T.calculus hr).point_surjective x
  obtain ⟨A',rfl⟩ := (T.calculus hr).point_surjective x'
  obtain ⟨B,rfl⟩ := (S.calculus hr).point_surjective y
  obtain ⟨B',rfl⟩ := (S.calculus hr).point_surjective y'
  obtain ⟨C,rfl⟩ := (U.calculus hr).point_surjective z
  obtain ⟨C',rfl⟩ := (U.calculus hr).point_surjective z'
  rw [tensor_triple,tensor_triple,tensor_triple,tensor_triple]
  symm
  exact aligned_call (fun i => WireCatalogue.cycle (T.V i) (S.V i) (U.V i)) _ _ _ _
    (fun i => (T.catalogue i).minimal_cycle (M.P i) (S.catalogue i) (U.catalogue i) (A.sys i) (B.sys i) (C.sys i))
    (fun i => (T.catalogue i).minimal_cycle (M.P i) (S.catalogue i) (U.catalogue i) (A'.sys i) (B'.sys i) (C'.sys i)) t

end
end ZilberPink.Spectrum.Presentation.Small

/-!
## Cross terms for the tensor product of completed wire presentations

If the length of the tensor powers of one displacement is
sublinear, its mixed term with every other displacement
vanishes. This consequence of the metric argument in §B5
of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, does not require a Hilbert space of centers.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} (M : Scales (L : Filter α)) {R : ℝ} (hr : 0 < R)

structure Displacement where
  T : Small M
  O : (T.calculus hr).Space
  x : (T.shifted hr).Complete O
  y : (T.shifted hr).Complete O

namespace Displacement
variable {M hr} (A B C : Displacement M hr)

def length := dist A.x A.y
def product : Displacement M hr :=
  ⟨A.T.mul B.T, (A.T.tensor B.T hr).map A.O B.O,
    (A.T.tensor B.T hr).complete A.O B.O A.x B.x,
    (A.T.tensor B.T hr).complete A.O B.O A.y B.y⟩

/-- Twice the mixed term in the preprint. -/
def cross := (A.product B).length^2 - A.length^2 - B.length^2

theorem length_swap : (A.product B).length = (B.product A).length :=
  ((A.T.tensor B.T hr).dist_swap (B.T.tensor A.T hr) A.O B.O (A.T.call_swap B.T hr) A.x A.y B.x B.y).symm

theorem cross_comm : A.cross B = B.cross A := by
  rw [cross,cross,length_swap A B]
  ring

theorem cross_bound : |A.cross B| ≤ 2*A.length*B.length :=
  Products.mixed_bound _ ((A.T.tensor B.T hr).isometry_left A.O B.O)
    ((A.T.tensor B.T hr).isometry_right A.O B.O) A.x A.y B.x B.y

theorem cross_add : A.cross (B.product C) = A.cross B + A.cross C := by
  let xy := A.T.tensor B.T hr
  let xz := A.T.tensor C.T hr
  let yz := B.T.tensor C.T hr
  let p := A.T.tensor (B.T.mul C.T) hr
  let q := B.T.tensor (A.T.mul C.T) hr
  let r := C.T.tensor (A.T.mul B.T) hr
  exact Products.mixed_add (xy.complete A.O B.O) (xz.complete A.O C.O) (yz.complete B.O C.O)
    (p.complete A.O (yz.map B.O C.O)) (q.complete B.O (xz.map A.O C.O)) (r.complete C.O (xy.map A.O B.O))
    (p.product_diagonals _ _) (q.product_diagonals _ _) (r.product_diagonals _ _) (xy.product_diagonals _ _)
    (p.dist_swap12 yz q xz A.O B.O C.O (A.T.call_exchange B.T C.T hr))
    (p.dist_rotate yz r xy A.O B.O C.O (A.T.call_cycle B.T C.T hr))
    A.x A.y B.x B.y C.x C.y

/-- Positive powers, with a dummy value at zero. -/
def power : ℕ → Displacement M hr
  | 0 => A
  | 1 => A
  | n+2 => (power (n+1)).product A

def Slow : Prop := Tendsto (fun n => (A.power n).length / (n:ℝ)) atTop (𝓝 0)

theorem cross_zero (h : B.Slow) : A.cross B = 0 := by
  refine Products.mixed_zero_of_sublinear A.length (fun n => A.cross (B.power n))
    (fun n => (B.power n).length) ?_ (fun _ _ => cross_bound _ _) h
  rintro (_|n) hn
  · omega
  exact cross_add _ _ _

theorem pythagoras (h : B.Slow) :
    (A.product B).length^2 = A.length^2 + B.length^2 := by
  have he := cross_zero A B h
  unfold cross at he
  linarith only [he]

end Displacement
end
end ZilberPink.Spectrum.Presentation

/-!
## Sublinear displacements and midpoints

Each tensor power sends all the points based at the same
anchor into a common completion and preserves midpoints.
The triangle inequality and midpoint contraction there
preserve sublinear growth of distances.
-/

namespace ZilberPink.Spectrum.Presentation.Small
open Filter Trace.Rectangle
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)} (T : Small M)
    {R : ℝ} (hr : 0 < R) (O : (T.calculus hr).Space)
local notation "X" => Shifted.Complete (T.shifted hr) O
local notation "mid" => HasMidpoints.half (Shifted.midpoints (T.shifted hr) O)

def step (x y : X) : Displacement M hr := ⟨T,O,x,y⟩

private theorem power_map (n : ℕ) :
    ∃ (S : Small M) (P : (S.calculus hr).Space) (f : X → (S.shifted hr).Complete P),
      (∀ x y, (T.step hr O x y).power n = S.step hr P (f x) (f y)) ∧
      (∀ x y, f (mid x y) = ((S.shifted hr).midpoints P).half (f x) (f y)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨T,O,id,fun _ _ => rfl,fun _ _ => rfl⟩
  | one => exact ⟨T,O,id,fun _ _ => rfl,fun _ _ => rfl⟩
  | more n _ ih =>
    obtain ⟨S,P,f,h,h'⟩ := ih
    let F := S.tensor T hr
    refine ⟨S.mul T,F.map P O,fun x => F.complete P O (f x) x,?_,?_⟩
    · intro x y
      rw [Displacement.power,h]
      rfl
    intro x y
    change F.complete P O (f (mid x y)) (mid x y) = _
    rw [h',F.product_half]

private theorem slow_bound {A B C : Displacement M hr} (ha : A.Slow) (hb : B.Slow)
    (h : ∀ n, (C.power n).length ≤ (A.power n).length + (B.power n).length) : C.Slow := by
  have ht := ha.add hb
  simp only [add_zero,← add_div] at ht
  exact squeeze_zero (fun _ => div_nonneg dist_nonneg (Nat.cast_nonneg _))
    (fun n => div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)) ht

theorem slow_around (x y z : X) (hy : (T.step hr O x y).Slow) (hz : (T.step hr O x z).Slow) :
    (T.step hr O y z).Slow := by
  apply slow_bound hr hy hz
  intro n
  obtain ⟨S,P,f,h,_⟩ := T.power_map hr O n
  rw [h,h,h]
  exact dist_triangle_left (f y) (f z) (f x)

private theorem half_swap {Y : Type*} [MetricSpace Y] (H : HasMidpoints Y) (x y : Y) :
    H.half x y = H.half y x := by
  have h := H.mid x y (H.half y x)
  obtain ⟨ha,hb⟩ := H.half_dists y x
  rw [dist_comm y x] at ha hb
  apply eq_of_dist_eq_zero
  nlinarith only [h,congrArg (· ^ 2) ha,congrArg (· ^ 2) hb]

theorem slow_half (x y u v : X) (hxy : (T.step hr O x y).Slow) (huv : (T.step hr O u v).Slow) :
    (T.step hr O (mid x u) (mid y v)).Slow := by
  apply slow_bound hr hxy huv
  intro n
  obtain ⟨S,P,f,h,h'⟩ := T.power_map hr O n
  rw [h,h,h,h',h']
  let H := (S.shifted hr).midpoints P
  change dist (H.half (f x) (f u)) (H.half (f y) (f v)) ≤ dist (f x) (f y) + dist (f u) (f v)
  have h₁ := H.half_contract (f u) (f x) (f y)
  rw [half_swap H (f u) (f x),half_swap H (f u) (f y)] at h₁
  have h₂ := H.half_contract (f y) (f u) (f v)
  have h₃ := dist_triangle (H.half (f x) (f u)) (H.half (f y) (f u)) (H.half (f y) (f v))
  linarith only [h₁,h₂,h₃,dist_nonneg (x:=f x) (y:=f y),dist_nonneg (x:=f u) (y:=f v)]

theorem slow_midpoint (x y z : X) (hy : (T.step hr O x y).Slow) (hz : (T.step hr O x z).Slow) :
    (T.step hr O x (mid y z)).Slow := by
  have h := T.slow_half hr O x y x z hy hz
  have he : mid x x = x := by
    have hx := (((T.shifted hr).midpoints O).half_dists x x).1
    rw [dist_self] at hx
    exact (dist_eq_zero.mp (by linarith only [hx])).symm
  rwa [he] at h

end
end ZilberPink.Spectrum.Presentation.Small
