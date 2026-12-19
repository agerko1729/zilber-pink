import ZilberPink.CuspEquationsData

/-! # Peripheral matrices of a transported pencil belong to actual monodromy -/

namespace ZilberPink.Coordinates.Variation

open Matrix JointCusp

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec k × Vec d → X} {b : X}
    {H : Vec k × Vec d → Mat r} {m : Fin k → ℕ} {T : Fin k → Mat r}

theorem monodromy_of_pencil (h : Pencils V.weight V.label (V.Q b) H T)
    (ht : ∀ x ∈ region k d, ∃ γ : Path (M.point (f (power m (down x.1),x.2))) (M.point b),
      (V.transportedFrame γ).val = H x) (i : Fin k) :
    ∃ γ : Path (M.point b) (M.point b), (V.transportChange γ).l = T i := by
  let x := (base k d).val
  have hx := (base k d).property
  obtain ⟨γ,hγ⟩ := ht x hx
  have he := ht (x.1+Pi.single i 1,x.2) ⟨shift_mem hx.1 i Complex.one_im,hx.2⟩
  rw [down_shift,h.shift _ hx] at he
  obtain ⟨δ,hδ⟩ := he
  refine ⟨γ.symm.trans δ,?_⟩
  have hu : IsUnit (H x).det := isUnit_iff_ne_zero.mpr (h.marked _ hx).1.basis
  have ha : (V.transportChange (γ.symm.trans δ)).l * H x = T i * H x := by
    rw [← hδ,← hγ,transportChange_trans_mul,RationalChange.mul_l,transportChange_symm_l]
    change _ * ((V.transportChange γ).l * _) = (V.transportChange δ).l * _
    rw [mul_assoc,← mul_assoc (V.transportChange γ).v,RationalChange.vl,one_mul]
  simpa only [mul_nonsing_inv_cancel_right _ _ hu] using congrArg (fun A : Mat r => A * (H x)⁻¹) ha

end ZilberPink.Coordinates.Variation
