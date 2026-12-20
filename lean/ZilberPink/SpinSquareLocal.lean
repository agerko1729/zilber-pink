import ZilberPink.SpinSquareRoot
import ZilberPink.FlatFormSteps
import ZilberPink.FirstMonodromyTransfer

/-!
# Twisting a global adapted frame to obtain local roots
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

theorem near_coord {x : Space P} {B : ℂ → Prop} (h : ∀ᶠ t in 𝓝 (coord x), B t) :
    (model P).Near x (B ∘ coord) := by
  have ha : Continuous (coord ∘ (model P).value) := continuous_subtype_val.comp (classicalLine P).symm.continuous
  exact ((model P).eventually_point_iff x _).mp ((ha.tendsto ((model P).point x)).eventually h)

variable {A : ℂ → Mat 3} (C : Realization V A) (j : Fin 3)

def top (i : Space P) (t : ℂ) : Vec 3 := (twist ((C.C i t)⁻¹)).col j

theorem analytic_top (i : Space P) (k : Fin 3) : AnalyticAt ℂ (fun t => top C j i t k) (coord i) := by
  let F := fun t => (C.C i t)⁻¹
  have ha := Infinitesimal.analytic_inv_family (FlatForm.analytic_frame C i) (C.det i)
  have hb (a b) : AnalyticAt ℂ (fun t => F t a b) (coord i) := LogDegree.analytic_entry ha a b
  have ht : AnalyticAt ℂ (fun t => (F t).det) (coord i) := by
    simp_rw [det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun k _ => hb (σ k) k
  exact ht.mul (hb k j)

theorem conic_top (i : Space P) (h : FlatForm.Adapted C (fun _ => 1)) (hq : SplitForm (V.Q i))
    (hw : V.weight < 2*V.label j) (hj : ∀ k, V.label k ≤ V.label j) :
    ∀ᶠ t in 𝓝 (coord i), Conic (top C j i t) := by
  filter_upwards [h.flat_steps i,C.equation_near i] with t ht hd
  let F := (C.C i t)⁻¹
  have hn : F.det ≠ 0 := by
    rw [show F = (C.C i t)⁻¹ from rfl,det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hd.1
  have hu : F.col j ≠ 0 := fun he => hn (det_eq_zero_of_column_eq_zero j fun k => congrFun he k)
  have he : top C j i t = F.det • F.col j := rfl
  rw [he]
  apply hq.top (V.polarized _ _ ht.1) hw hj _ (smul_ne_zero hn hu)
  rw [←ht.2,FlatForm.flat,mul_one]
  obtain ⟨v,hv,he⟩ := piece_le_step le_rfl (column_in_piece V.label F j)
  exact ⟨F.det • v,fun k hk => by simp [hv k hk],by rw [mulVec_smul,he];rfl⟩

theorem near_top (i : Space P) :
    (model P).Near i fun x => x ∈ V.patch i ∧
      top C j i (coord x) = (twist (cx (V.change i x x))).mulVec (top C j x (coord x)) := by
  refine ((V.openPatch _ _ (V.covers i)).and (C.overlap i)).mono fun x hx => ⟨hx.1,?_⟩
  let e := V.transition hx.1 (V.covers x)
  have he : C.C x (coord x) * e.v = C.C i (coord x) := hx.2 hx.1
  have hh : (C.C i (coord x))⁻¹ = e.l * (C.C x (coord x))⁻¹ := by
    apply inv_eq_left_inv
    rw [←he,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (C.det x)),e.lv]
  unfold top
  rw [hh,twist_mul]
  rfl

end
end ZilberPink.Fuchsian.SpinSquare
