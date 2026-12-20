import ZilberPink.GaloisFunctionModel
import ZilberPink.RiemannArithmeticGalois

/-! Profinite turns and conjugates of the pulled-back finite covers. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace PlaneFunction

variable {P Q : Finset ℂ} {n N : ℕ} (F : PlaneFunction P Q) {M K : Model Q n}
    (hM : F.Fits M N) (hK : F.Fits K N) {σ : ℂ ≃+* ℂ}

def layer (x : punctured P) : (F.pull M hM).layer x ≃ M.layer (F.map x) :=
  BaseChange.layer F.map M.π x

theorem layer_turn (x : punctured P) (u : (F.pull M hM).layer x) (a : Completed x) :
    F.layer hM x ((F.pull M hM).turn x a u) =
      M.turn (F.map x) (F.completed x a) (F.layer hM x u) := by
  apply Trace.completed_ext
    ((continuous_of_discreteTopology (f:=F.layer hM x)).comp ((F.pull M hM).continuous_turn x u))
    ((M.continuous_turn _ (F.layer hM x u)).comp (Trace.completedMap_continuous (F.loops x))) _ a
  intro g
  simp only [comp_apply,Trace.completedMap_eta,Model.turn_eta]
  exact BaseChange.monodromy F.map M.S.cover u g

variable (h : M.Conjugate σ K) (hp : ∀ z, z ∈ P ↔ σ z ∈ P) (hf : F.Fixed σ)

def rotate (t : F.Pull M) : F.Pull K :=
  ⟨(⟨σ (F.point M t).val,(hp _).not.mp (F.point M t).property⟩,h.map (F.sheet M t)),Subtype.ext (by
    change (K.π (h.map (F.sheet M t))).val = F.val (σ (F.point M t).val)
    rw [h.proj,hf.val]
    exact congrArg (fun z : punctured Q => σ z.val) t.property)⟩

theorem rotate_pos (t : F.Pull M) :
    (F.pull K hK).F.pos (F.rotate h hp hf t) = σ ∘ (F.pull M hM).F.pos t := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have he : K.F.v (h.map (F.sheet M t)) j = σ (M.F.v (F.sheet M t) j) := congrFun (h.pos _) j.succ
  change (F.b.eval (σ (F.point M t).val))^N * K.F.v (h.map (F.sheet M t)) j =
    σ ((F.b.eval (F.point M t).val)^N * M.F.v (F.sheet M t) j)
  rw [he,hf.2,map_mul,map_pow]

include h hp hf in
theorem conjugate : (F.pull M hM).Conjugate σ (F.pull K hK) := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,F.rotate_pos hM hK h hp hf t⟩
  rintro _ ⟨t,rfl⟩
  have hh (z) : z ∈ P ↔ σ.symm z ∈ P := by simpa using (hp (σ.symm z)).symm
  let u := F.rotate h.symm hh hf.symm t
  refine ⟨_,mem_range_self u,?_⟩
  change σ ∘ (F.pull M hM).F.pos u = _
  rw [show (F.pull M hM).F.pos u = _ from F.rotate_pos hK hM h.symm hh hf.symm t]
  exact funext fun _ => σ.apply_symm_apply _

theorem layer_lift {x : punctured P} (hx : σ x.val = x.val) (hy : σ (F.map x).val = (F.map x).val)
    (u : (F.pull M hM).layer x) :
    F.layer hK x ((F.conjugate hM hK h hp hf).lift hx u) = h.lift hy (F.layer hM x u) := by
  have he := (F.pull K hK).F.pos_inj (((F.conjugate hM hK h hp hf).pos u.val).trans
    (F.rotate_pos hM hK h hp hf u.val).symm)
  exact Subtype.ext (congrArg (F.sheet K) he)

end PlaneFunction

end
end ZilberPink.RiemannCover
