import ZilberPink.RealScaleRoots

/-!
# Simple real roots have real representatives
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

open Polynomial

def bar : D.R →+* D.R where
  toFun x := ⟨fun n => star (x.val n),Moderate.of_norm_le x.property (.of_forall fun _ => (norm_star _).le)⟩
  map_one' := Subtype.ext (funext fun _ => star_one ℂ)
  map_zero' := Subtype.ext (funext fun _ => star_zero ℂ)
  map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul (starRingEnd ℂ) _ _)
  map_add' := fun _ _ => Subtype.ext (funext fun _ => star_add _ _)

def IsReal (x : D.R) : Prop := D.bar x = x

variable {D} {x y : D.R} {f : Polynomial D.R}

theorem reduce_bar (he : D.reduce x = D.reduce y) : D.reduce (D.bar x) = D.reduce (D.bar y) := by
  rw [D.reduce_eq] at he ⊢
  refine he.of_norm_le (.of_forall fun n => ?_)
  change ‖star (x.val n) - star (y.val n)‖ ≤ _
  rw [←star_sub,norm_star]

theorem IsReal.at (h : D.IsReal x) (n : ℕ) : star (D.coord n x) = D.coord n x := congrArg (D.coord n) h

def realPart (x : D.R) : D.R :=
  ⟨fun n => (x.val n).re,Moderate.of_norm_le x.property (.of_forall fun n => by
    rw [Complex.norm_real,Real.norm_eq_abs];exact Complex.abs_re_le_norm _)⟩

theorem realPart_real (x : D.R) : D.IsReal (realPart x) :=
  Subtype.ext (funext fun _ => Complex.conj_ofReal _)

theorem exists_real_root (hr : f.map D.bar = f) (hx : D.IsReal x)
    (hl : D.reduce f.leadingCoeff ≠ 0) (hz : D.reduce (f.eval x) = 0)
    (hd : D.reduce (f.derivative.eval x) ≠ 0) :
    ∃ y : D.R, D.IsReal y ∧ D.reduce y = D.reduce x ∧ ∀ᶠ n in (D.L : Filter ℕ), D.coord n (f.eval y) = 0 := by
  obtain ⟨y,he,hy⟩ := exists_close_root hl hz
  have hy' : D.reduce (D.bar y) = D.reduce y :=
    (reduce_bar he).trans ((congrArg D.reduce hx).trans he.symm)
  have ht : ∀ᶠ n in (D.L : Filter ℕ), D.coord n (f.eval y) = D.coord n (f.eval (D.bar y)) := by
    have hv : f.eval (D.bar y) = D.bar (f.eval y) := by rw [←eval_map_apply,hr]
    filter_upwards [hy] with n hn
    rw [hv]
    change D.coord n (f.eval y) = star (D.coord n (f.eval y))
    rw [hn,star_zero]
  have hr' := close_root_unique hy'.symm ((reduce_eval_eq he _).trans_ne hd) ht
  have he' : ∀ᶠ n in (D.L : Filter ℕ), D.coord n (realPart y) = D.coord n y := by
    filter_upwards [hr'] with n hn
    have hb := congrArg Complex.im hn
    change (y.val n).im = -(y.val n).im at hb
    exact Complex.ext rfl (by change 0 = (y.val n).im; linarith)
  refine ⟨realPart y,realPart_real y,?_,?_⟩
  · rw [←he,←sub_eq_zero,←map_sub]
    exact D.reduce_of_zero (he'.mono fun n h => by rw [map_sub,h,sub_self])
  filter_upwards [he',hy] with n hn hy
  rw [←eval_map_apply,hn,eval_map_apply,hy]
end Data
end
end ZilberPink.Precision.RealScale
