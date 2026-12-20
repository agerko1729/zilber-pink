import ZilberPink.TotalFamilyOrder
import ZilberPink.BoundaryFamilyGlobal

/-! A monodromy criterion at one point that gives vanishing for
every graded section of subpower norm in nonzero degree. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open AffineLine EndHodge HiggsGerm
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {x : Space P} {u : Vec r}

def Fixed (V : Variation (model P) r) (x : Space P) (u : Vec r) :=
  ∀ e ∈ V.monodromyGroup x, e.l.mulVec u = u

def NoHighFixed (V : Variation (model P) r) (x : Space P) :=
  ∀ u, Fixed V x u → u ∈ step V.label (V.H x x) 1 → u = 0

theorem Fixed.conj (h : Fixed V x u) : Fixed V x (star u) := by
  intro e he
  rw [←e.star_mulVec_l,h e he]

theorem Fixed.algebraic (h : Fixed V x u) {A : Mat r} (hA : A ∈ V.algebraicMonodromy x) : A.mulVec u = u := by
  funext i
  have hr : FrameRegular (fun T : Mat r => T.mulVec u i) :=
    FrameRegular.sum Finset.univ fun j => (FrameRegular.entry i j).mul (FrameRegular.const (u j))
  have he : A.mulVec u i + (-u i) = 0 := by
    apply (hr.add (FrameRegular.const (-u i))).zero_of_mem_closure
      (by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero) _ hA
    rintro _ ⟨e,he,rfl⟩
    rw [h e he,add_neg_cancel]
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)

theorem piece_high_zero {B : Mat r} {a : Fin r → ℤ} (hd : B.det ≠ 0)
    (hp : u ∈ piece a B 0) (hs : u ∈ step a B 1) : u = 0 := by
  obtain ⟨v,hv,rfl⟩ := hp
  have hh := (mem_step_iff a B (isUnit_iff_ne_zero.mpr hd) _ _).mp hs
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec] at hh
  have hv' : v = 0 := by
    funext i
    by_cases hi : a i = 0
    · exact hh i (by omega)
    exact hv i hi
  rw [hv',mulVec_zero]

theorem noHighFixed_of_full (hw : V.weight = 0) {z : Space P} (h : V.FullMonodromyLie (smooth P) z) (x : Space P) :
    NoHighFixed V x := by
  intro u hu hs
  have hd := (V.polarized _ _ (V.covers x)).basis
  apply piece_high_zero hd _ hs
  apply (weightZero_piece_iff hd _ _).mpr
  intro t ht
  have hA := h.torus_le_at x (torusOperator_mem _ _ _ hd ht)
  rw [hw] at hA
  simpa only [zpow_zero,one_smul] using hu.algebraic hA

theorem NoHighFixed.vanish (h : NoHighFixed V x) (hw : V.weight = 0) {p : ℤ} (hp : p ≠ 0)
    {f : Space P → Vec r} (hf : Field V p f) (hg : HiggsGerm.Subpower P (size V p f)) : f = 0 := by
  have he : Fixed V x (f x) := by
    rintro _ ⟨γ,rfl⟩
    exact hf.transport hg γ
  have hh : f x = 0 := by
    rcases lt_or_gt_of_ne hp with hm | hm
    · have h' := (V.polarized _ _ (V.covers x)).realForm _ _ (hf.pure x)
      have he' := h _ he.conj (piece_le_step (by omega) h')
      simpa only [star_star,star_zero] using congrArg star he'
    exact h _ he (piece_le_step (by omega) (hf.pure x))
  letI := (model P).pathConnected_points
  funext y
  have h := hf.transport hg (PathConnectedSpace.somePath ((model P).point x) ((model P).point y))
  simpa [hh] using h.symm

theorem NoHighFixed.endVanishing (h : NoHighFixed V.endomorphisms x) : EndVanishing V :=
  fun _ hp _ hf hg => h.vanish rfl hp hf hg

end
end ZilberPink.Fuchsian.TotalFamily
