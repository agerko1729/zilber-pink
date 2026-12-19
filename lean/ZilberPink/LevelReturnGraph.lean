import ZilberPink.LevelReturnCover

/-!
# Equations of a graph agree with each set of curve coordinates
-/

namespace ZilberPink.RiemannCover.Arrow

open Set Function
noncomputable section

variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {N : Model P m} (B : Arrow M N)

def input (n m : ℕ) : Fin (n+1) → Fin (n+m+1) := Fin.cons 0 (fun i => (Fin.castAdd m i).succ)

def output (n m : ℕ) : Fin (m+1) → Fin (n+m+1) := Fin.cons 0 (fun i => (Fin.natAdd n i).succ)

theorem input_at (z : M.Ω) (i : Fin (n+1)) : B.joint.pos z (input n m i) = M.F.pos z i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [input,Fin.cons_succ]
    change Fin.append (M.F.v _) _ (Fin.castAdd m i) = M.F.v _ i
    rw [Fin.append_left]

theorem output_at (z : M.Ω) (i : Fin (m+1)) : B.joint.pos z (output n m i) = N.F.pos (B.map z) i := by
  induction i using Fin.cases with
  | zero => exact (congrArg Subtype.val (B.proj z)).symm
  | succ i =>
    simp only [output,Fin.cons_succ]
    change Fin.append _ (N.F.v _) (Fin.natAdd n i) = N.F.v _ i
    rw [Fin.append_right]

theorem indices (i : Fin (n+m+1)) : i ∈ range (input n m) ∨ i ∈ range (output n m) := by
  induction i using Fin.cases with
  | zero => exact .inl ⟨0,rfl⟩
  | succ i =>
    induction i using Fin.addCases with
    | left j => exact .inl ⟨j.succ,by rw [input,Fin.cons_succ]⟩
    | right j => exact .inr ⟨j.succ,by rw [output,Fin.cons_succ]⟩

theorem realize_graph [ConnectedSpace M.Ω] {v : Coordinates.Vec (n+m+1)} {z : M.Ω}
    (hv : v ∈ B.joint.affine) (hz : ∀ i, v (input n m i) = M.F.pos z i) : v = B.joint.pos z := by
  obtain ⟨u,hu⟩ := B.joint.realized ⟨v,hv⟩
  have h : u = z := M.F.pos_inj (funext fun i => (B.input_at u i).symm.trans ((congrFun hu _).trans (hz i)))
  exact h ▸ hu.symm

end
end ZilberPink.RiemannCover.Arrow
