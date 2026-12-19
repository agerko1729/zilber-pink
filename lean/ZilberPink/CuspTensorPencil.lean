import ZilberPink.CuspTensorPower
import ZilberPink.CuspTensorMonodromy

/-! # Recovering a power chart from a marked pencil -/

namespace ZilberPink.Coordinates.Variation

open Matrix JointCusp

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec k × Vec d → X} {b : X}
    {H : Vec k × Vec d → Mat r} {m : Fin k → ℕ} {T : Fin k → Mat r}

theorem powerCusp_of_pencil (hk : 0 < k) (hm : ∀ i, 0 < m i) (h : Pencils V.weight V.label (V.Q b) H T)
    (ht : ∀ x ∈ region k d, ∃ γ : Path (M.point (f (power m (down x.1),x.2))) (M.point b),
      (V.transportedFrame γ).val = H x) :
    ∃ (P : V.PowerCusp f) (l : ℕ), 0 < l ∧ P.center = b ∧ P.m = (fun i => l * m i) ∧
      P.H = fun x => H (scale (fun _ => l) x.1,x.2) := by
  choose γ hγ using V.monodromy_of_pencil h ht
  let e := fun i => V.transportChange (γ i)
  have he : Pencils V.weight V.label (V.Q b) H (fun i => (e i).l) := by
    simpa only [e,hγ] using h
  obtain ⟨l,N,hl,hn,hN⟩ := he.exists_uniform_logs (fun i => V.transportChange_integral _)
  let a := fun _ : Fin k => l
  let c := fun i => l * m i
  have hh := he.scaled (m := a) (fun _ => hl) hN
  obtain ⟨F,hF⟩ := hh.exists_unwinds hn hk
  have hd (z : Vec k) : power m (down (scale a z)) = power c (down z) := by
    rw [down_scale]
    exact funext fun i => (pow_mul (down z i) l (m i)).symm
  have hx (x : Vec k × Vec d) (hx : x ∈ region k d) :
      ∃ γ : Path (M.point (f (power c (down x.1),x.2))) (M.point b),
        (V.transportedFrame γ).val = H (scale a x.1,x.2) := by
    rw [← hd]
    exact ht (scale a x.1,x.2) ⟨scale_mem (fun _ => hl) hx.1,hx.2⟩
  exact ⟨⟨b,_,F,c,N,fun i => Nat.mul_pos hl (hm i),hn,hh,hF,hx⟩,l,hl,rfl,rfl,rfl⟩

end ZilberPink.Coordinates.Variation
