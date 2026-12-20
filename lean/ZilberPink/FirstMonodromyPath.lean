import ZilberPink.FirstMonodromyGerms

/-! Transport by analytic continuation, including composition and homotopy. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Set Filter unitInterval
open scoped Topology
noncomputable section

variable {D : Set ℂ} {α : Type} {R : (ℂ → α) → ℂ → Prop} {x y : D}

structure Transport (D : Set ℂ) (R : (ℂ → α) → ℂ → Prop) where
  move : ∀ {x y : D}, Path x y → α ≃ α
  compose : ∀ {x y z : D} (γ : Path x y) (δ : Path y z), move (γ.trans δ) = (move γ).trans (move δ)
  homotopic : ∀ {x y : D} {γ δ : Path x y}, γ.Homotopic δ → move γ = move δ
  continuation : ∀ {x y : D} (γ : Path x y) (a : α), ∃ f, Along R γ f ∧ f 0 = a ∧ f 1 = move γ a

namespace Table

variable (C : Table D R) [TopologicalSpace α] [DiscreteTopology α]

private def lift (γ : Path x y) (a : α) : C(I,C.bundle.TotalSpace) :=
  C.covering.liftPath γ ⟨x,a⟩ γ.source

private theorem lift_proj (γ : Path x y) (a : α) (t : I) :
    (C.lift γ a t).1 = γ t := congrFun (C.covering.liftPath_lifts γ ⟨x,a⟩ γ.source) t

private theorem lift_along (γ : Path x y) (a : α) :
    Along R γ (fun t => (C.lift γ a t).2) := by
  intro s
  let i := γ s
  let e := C.bundle.localTriv i
  let g := fun t => (e (C.lift γ a t)).2
  have he : C.lift γ a s ∈ e.source := by
    change (C.lift γ a s).1.val ∈ C.patch i
    rw [C.lift_proj]
    exact C.mem i
  have hc : ContinuousAt g s :=
    ((e.toOpenPartialHomeomorph.continuousAt he).comp (C.lift γ a).continuous.continuousAt).snd
  have hh : ∀ᶠ t in 𝓝 s, g t = g s := by simpa only [ContinuousAt,nhds_discrete α,tendsto_pure] using hc
  refine ⟨fun z => C.read i z (g s),C.solves i (g s) _ (C.mem i),?_⟩
  filter_upwards [hh] with t ht
  rw [← ht,← C.lift_proj γ a t]
  let p := C.lift γ a t
  change (show α from p.2) = C.read i p.1.val ((C.read i p.1.val).symm (C.read p.1 p.1.val p.2))
  rw [Equiv.apply_symm_apply,C.initial]

private def move (γ : Path x y) : α ≃ α :=
  let q := Path.Homotopic.Quotient.mk γ
  let e := Equiv.ofBijective (C.covering.monodromy q) (C.covering.monodromy_bijective q)
  ((C.fiber x).trans e).trans (C.fiber y).symm

private theorem move_fiber (γ : Path x y) (a : α) :
    C.fiber y (C.move γ a) = C.covering.monodromy (.mk γ) (C.fiber x a) :=
  (C.fiber y).apply_symm_apply _

private def byCovering : Transport D R where
  move := C.move
  compose γ δ := by
    apply Equiv.ext
    intro a
    apply (C.fiber _).injective
    rw [Equiv.trans_apply,C.move_fiber,C.move_fiber,C.move_fiber,Path.Homotopic.Quotient.mk_trans,
      C.covering.monodromy_trans_apply]
  homotopic {x y γ δ} h := by
    have he : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ := Quotient.sound h
    apply Equiv.ext
    intro a
    apply (C.fiber y).injective
    rw [C.move_fiber,C.move_fiber,he]
  continuation {x y} γ a := by
    refine ⟨_,C.lift_along γ a,?_,rfl⟩
    exact congrArg (fun p : C.bundle.TotalSpace => (show α from p.2))
      (C.covering.liftPath_zero γ ⟨x,a⟩ γ.source)

end Table

def Table.transport (C : Table D R) : Transport D R := by
  letI : TopologicalSpace α := ⊥
  letI : DiscreteTopology α := ⟨rfl⟩
  exact C.byCovering

theorem Table.endpoint (C : Table D R) {γ : Path x y} {f : I → α} (hf : Along R γ f) :
    C.transport.move γ (f 0) = f 1 := by
  obtain ⟨g,hg,h₀,h₁⟩ := C.transport.continuation γ (f 0)
  rw [C.eq_of_same hg hf h₀] at h₁
  exact h₁.symm

end
end ZilberPink.Fuchsian.Infinitesimal
