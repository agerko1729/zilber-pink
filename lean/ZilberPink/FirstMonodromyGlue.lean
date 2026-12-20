import ZilberPink.FirstMonodromyPath

/-! A fixed initial value for every loop gives a single-valued solution. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Set Filter unitInterval Metric
open scoped Topology
noncomputable section

variable {D : Set ℂ} {α : Type} {R : (ℂ → α) → ℂ → Prop} {x y : D}

theorem Table.on_segment (C : Table D R) {G : ℂ → α} {z : ℂ} {r : ℝ}
    (h : ball z r ⊆ D) (hr : ∀ w ∈ ball z r, ∀ᶠ t in 𝓝 w, R G t)
    (hx : x.val ∈ ball z r) (hy : y.val ∈ ball z r) :
    ∃ γ : Path x y, C.transport.move γ (G x.val) = G y.val := by
  obtain ⟨γ,hγ⟩ := ((convex_ball z r).isPathConnected ⟨_,hx⟩).joinedIn x.val hx y.val hy
  let δ : Path x y := {
    toFun := fun t => ⟨γ t,h (hγ t)⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  have ha : Along R δ (fun t => G (γ t)) := fun t =>
    ⟨G,hr _ (hγ t),Eventually.of_forall fun _ => rfl⟩
  refine ⟨δ,?_⟩
  simpa only [γ.source,γ.target] using C.endpoint ha

theorem Table.global (C : Table D R) [PathConnectedSpace D] (ho : IsOpen D) (a : α)
    (he : ∀ γ : Path x x, C.transport.move γ a = a)
    (hl : ∀ y ∈ D, ∀ F G, F =ᶠ[𝓝 y] G → R G y → R F y) :
    ∃ F, (∀ y ∈ D, R F y) ∧ F x.val = a := by
  classical
  let T := C.transport
  let F := fun y : ℂ => if hy : y ∈ D then T.move (PathConnectedSpace.somePath x ⟨y,hy⟩) a else a
  have value {y : D} (γ : Path x y) : F y.val = T.move γ a := by
    simp only [F,dif_pos y.property]
    apply (T.move γ.symm).injective
    rw [← Equiv.trans_apply,← T.compose,← Equiv.trans_apply,← T.compose]
    exact (he _).trans (he _).symm
  refine ⟨F,?_,(value (Path.refl x)).trans (he _)⟩
  intro z hz
  let i : D := ⟨z,hz⟩
  let G := fun t => C.read i t (F z)
  have hi : G z = F z := C.initial i _
  apply hl z hz F G _ (C.solves i (F z) z (C.mem i)).self_of_nhds
  obtain ⟨r,hp,hr⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter (C.open_patch i)).mem_nhds (show z ∈ D ∩ C.patch i from ⟨hz,C.mem i⟩))
  filter_upwards [ball_mem_nhds z hp] with y hy
  let j : D := ⟨y,(hr hy).1⟩
  obtain ⟨δ,hδ⟩ := C.on_segment (G := G) (x := i) (y := j) (fun _ h => (hr h).1)
    (fun t ht => C.solves i (F z) t (hr ht).2) (mem_ball_self hp) hy
  let γ := PathConnectedSpace.somePath x i
  calc
    F y = T.move (γ.trans δ) a := value (γ.trans δ)
    _ = T.move δ (T.move γ a) := by rw [T.compose,Equiv.trans_apply]
    _ = T.move δ (G z) := by rw [hi,← value γ]
    _ = G y := hδ

end
end ZilberPink.Fuchsian.Infinitesimal
