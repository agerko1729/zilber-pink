import ZilberPink.ZECircle
import ZilberPink.YPPlane

/-!
# Peripheral elements of the fundamental group

On the pointed path cover a peripheral label is exactly
the class of a path to the circle, followed by one turn
and the reverse path. The circle at infinity has the
positive orientation in the affine coordinate.
-/

namespace ZilberPink.PathCover

open Energy.Hermitian
open Path.Homotopic.Quotient

variable {P : Finset ℂ} {w : punctured P} {a : FundamentalGroup (punctured P) w} {p : ℂ} {r : ℝ}

theorem peripheralLoop_iff : PeripheralLoop (puncturedCover P w) p r a ↔
    ∃ (y : punctured P) (η : Path w y) (γ : Path y y),
      (∀ t, (γ t).val = around p r t.val) ∧ a.toPath = mk ((η.trans γ).trans η.symm) := by
  constructor
  · rintro ⟨q,δ,hδ⟩
    let γ : Path q.proj q.proj := δ.map continuous_proj
    obtain ⟨η,hη⟩ := mk_surjective q.path
    refine ⟨q.proj,η,γ,hδ,?_⟩
    have hh := path_eq (puncturedCover P w).cover q (deck a q) (mk δ)
    change mk γ = q.path.symm.trans (a.toPath.trans q.path) at hh
    rw [mk_trans,mk_trans,mk_symm,hη,hh,← trans_assoc q.path,trans_symm,refl_trans,
      trans_assoc,trans_symm,trans_refl]
  rintro ⟨y,η,γ,hγ,ha⟩
  let q : Total w := ⟨y,mk η⟩
  have he : deck a q = extend q γ := by
    change Total.mk y (a.toPath.trans (mk η)) = Total.mk y ((mk η).trans (mk γ))
    rw [ha,mk_trans,mk_trans,mk_symm,trans_assoc,symm_trans,trans_refl]
  exact ⟨q,(lift q γ).cast rfl he,hγ⟩

end ZilberPink.PathCover
