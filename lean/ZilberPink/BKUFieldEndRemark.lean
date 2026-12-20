import ZilberPink.ArithmeticPatch
import ZilberPink.MarkedImage

/-!
# Changing the Betti marking of an arithmetic patch

Right multiplication of the comparison by the inverse transition
matrix leaves the de Rham frame and connection unchanged.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d n : ℕ} {w : Vec d → Vec n} {c S : Vec d → Mat r}

noncomputable def BaseDeRham.remark (D : BaseDeRham w c S)
    (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0) (e : RationalChange r) :
    BaseDeRham w (fun t => c t * e.v) (fun t => e.l * S t) where
  Γ := D.Γ
  connectionRegular := D.connectionRegular
  flagRegular i j := by
    apply (D.flagRegular i j).congr
    refine Eventually.of_forall fun t => ?_
    change (c t * S t) i j = (c t * e.v * (e.l * S t)) i j
    rw [mul_assoc (c t), ← mul_assoc e.v, e.vl, one_mul]
  horizontal := by
    have ha : ∀ᶠ t in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun u => c u i j) t :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => (hc i j).eventually_analyticAt
    filter_upwards [D.horizontal, ha] with t hh ht v
    have hconst : derivativeAt (fun _ : Vec d => e.v) t v = 0 := by
      ext i j
      change fderiv ℂ (fun _ : Vec d => e.v i j) t v = 0
      simp
    rw [derivativeAt_mul (Ψ := fun _ => e.v) (fun i j => (ht i j).differentiableAt)
      (fun _ _ => differentiableAt_const _) v, hconst, mul_zero, zero_add, hh v, neg_mul, mul_assoc]

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

/-- Use any marking defined at the center of the patch. -/
noncomputable def remarkAt (i : X) (hi : x ∈ V.patch i) : V.ArithmeticPatch L where
  i := i
  mem := hi
  S t := (V.transition hi D.mem).l * D.S t
  frame := by
    apply D.frame.of_change _ (V.transition hi D.mem).det_left_ne_zero
    have h := (V.openPatch i x hi).and
      ((V.openPatch D.i x D.mem).and (V.locallyConstant i D.i x hi D.mem))
    have hn : M.Near (L.g 0) (fun y => y ∈ V.patch i ∧ y ∈ V.patch D.i ∧
        V.change i D.i y = V.change i D.i x) := by rw [L.center]; exact h
    filter_upwards [L.plot.eventually_of_near hn] with t ht p
    have he : (V.transition ht.1 ht.2.1).l = (V.transition hi D.mem).l :=
      congrArg (fun A => A.map (Int.castRingHom ℂ)) ht.2.2
    rw [← he]
    exact V.transition_step ht.1 ht.2.1 p
  c t := D.c t * (V.transition hi D.mem).v
  analytic := analytic_mul_frame D.analytic (fun _ _ => analyticAt_const)
  invertible := by
    rw [Matrix.det_mul]
    exact mul_ne_zero D.invertible (Matrix.det_ne_zero_of_left_inverse (V.transition hi D.mem).lv)
  deRham := D.deRham.remark D.analytic (V.transition hi D.mem)

@[simp] theorem remarkAt_i (i : X) (hi : x ∈ V.patch i) :
    (D.remarkAt i hi).i = i := rfl

@[simp] theorem remarkAt_c (i : X) (hi : x ∈ V.patch i) (t : Vec d) :
    (D.remarkAt i hi).c t = D.c t * (V.transition hi D.mem).v := rfl

@[simp] theorem remarkAt_S (i : X) (hi : x ∈ V.patch i) (t : Vec d) :
    (D.remarkAt i hi).S t = (V.transition hi D.mem).l * D.S t := rfl

/-- Use the preferred marking at the center. -/
noncomputable def remark : V.ArithmeticPatch L := D.remarkAt x (V.covers x)

@[simp] theorem remark_i : D.remark.i = x := rfl

@[simp] theorem remark_c (t : Vec d) :
    D.remark.c t = D.c t * (V.transition (V.covers x) D.mem).v := rfl

@[simp] theorem remark_S (t : Vec d) :
    D.remark.S t = (V.transition (V.covers x) D.mem).l * D.S t := rfl

@[simp] theorem remark_Γ : D.remark.deRham.Γ = D.deRham.Γ := rfl

end Variation.ArithmeticPatch
end ZilberPink.Coordinates
