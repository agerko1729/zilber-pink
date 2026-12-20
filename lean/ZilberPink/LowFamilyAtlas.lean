import ZilberPink.LowFamilyBall
import ZilberPink.HodgePatchesPoles

/-!
# Arithmetic parameter charts for local families of configurations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Infinitesimal.Equations.ProjectionPatches
open Fuchsian.Infinitesimal.Equations.Filtered.Exceptional

namespace Configuration

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : X → Finset ℂ}
    {x : X} {y : Y} {k n q : ℕ}

/-- Extra coordinates can describe a base of dimension larger
than that of the image in configuration space. -/
structure Patch (P : X → Finset ℂ) (x : X) (k n q : ℕ) where
  D : ParameterBall k n
  b : Vec k
  member : b ∈ D.U
  s : Fin q → Fin n
  f : Vec k → X
  atCenter : f b = x
  continuous : ∀ t ∈ D.U, ContinuousAt f t
  near : ∀ W ∈ 𝓝 b, f '' W ∈ 𝓝 x
  deleted_eq : ∀ t ∈ D.U, deleted s (D.g t) = P (f t)

def Atlas (P : X → Finset ℂ) := ∀ x, ∃ k n q, Nonempty (Patch P x k n q)

variable (E : Patch P x k n q)

theorem Patch.open_test {A : Set X} (h : ∀ᶠ t in 𝓝 E.b, E.f t ∈ A) : A ∈ 𝓝 x :=
  mem_of_superset (E.near _ h) (image_preimage_subset _ _)

theorem Patch.lift {p : Y → X} (hp : IsLocalHomeomorph p) (h : p y = x) :
    ∃ F : Patch (P ∘ p) y k n q, F.D.g F.b = E.D.g E.b ∧ F.s = E.s := by
  obtain ⟨e,hy,he⟩ := hp y
  have hm : e y = x := by rw [← he,h]
  have hx : x ∈ e.target := hm ▸ e.map_source hy
  have h₀ : e.symm x = y := hm ▸ e.left_inv hy
  have ht := (E.continuous _ E.member).tendsto
  rw [E.atCenter] at ht
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (inter_mem (E.D.openU.mem_nhds E.member)
    (ht.eventually (e.open_target.mem_nhds hx)))
  let D : ParameterBall k n :=
    ⟨Metric.ball E.b r,Metric.isOpen_ball,convex_ball _ _,E.D.g,E.D.G,
      fun t ht => E.D.analytic t (hU ht).1,fun t ht => E.D.inverse t (hU ht).1,
      fun t ht => E.D.regular t (hU ht).1,fun t ht => E.D.recovers t (hU ht).1⟩
  let g := e.symm ∘ E.f
  have hc : g E.b = y := (congrArg e.symm E.atCenter).trans h₀
  have hn : ∀ W ∈ 𝓝 E.b, g '' W ∈ 𝓝 y := by
    intro W hW
    have ht := (e.continuousAt hy).tendsto
    rw [hm] at ht
    filter_upwards [e.open_source.mem_nhds hy,ht.eventually (E.near W hW)] with z hz hm
    obtain ⟨t,ht,he⟩ := hm
    exact ⟨t,ht,(congrArg e.symm he).trans (e.left_inv hz)⟩
  have hd : ∀ t ∈ D.U, deleted E.s (D.g t) = P (p (g t)) := by
    intro t ht
    rw [he,show e (g t) = E.f t from e.right_inv (hU ht).2]
    exact E.deleted_eq t (hU ht).1
  exact ⟨⟨D,E.b,Metric.mem_ball_self hr,E.s,g,hc,fun t ht =>
    (e.symm.continuousAt (hU ht).2).comp (E.continuous _ (hU ht).1),hn,hd⟩,rfl,rfl⟩

theorem Atlas.lift (h : Atlas P) {p : Y → X} (hp : IsLocalHomeomorph p) : Atlas (P ∘ p) := by
  intro y
  obtain ⟨k,n,q,⟨E⟩⟩ := h (p y)
  obtain ⟨F,_,_⟩ := E.lift hp (y := y) rfl
  exact ⟨k,n,q,⟨F⟩⟩

end Configuration
end
end ZilberPink.Coordinates
