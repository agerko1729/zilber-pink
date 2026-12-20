import ZilberPink.CharacterTubeExact
import ZilberPink.CharacterTransport

/-!
# Moving an arbitrary based loop along a parameter path
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover unitInterval
namespace Family
variable {B A : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)

abbrev Loop (x : B) := Path (D.X x).w (D.X x).w

def rebase {x y : B} (h : x = y) (α : D.Loop x) : D.Loop y := h ▸ α

theorem rebase_val {x y : B} (h : x = y) (α : D.Loop x) (t : I) :
    (D.rebase h α t).val = (α t).val := by subst y; rfl

def evaluate (u : (D.sheets A).Total) (α : D.Loop u.proj) := u.label (.fromPath (.mk α))

theorem same_evaluation {u v : (D.sheets A).Total} (h : u = v)
    {α : D.Loop u.proj} {β : D.Loop v.proj} (he : ∀ t, (α t).val = (β t).val) :
    D.evaluate u α = D.evaluate v β := by
  subst v
  have : α = β := by ext t; exact he t
  rw [this]

variable {x y : B} (γ : Path x y) (α : D.Loop x)

theorem along_path : ∃ a : ∀ s : I, D.Loop (γ s),
    Continuous (fun p : I × I => (a p.1 p.2).val) ∧ ∀ t, (a 0 t).val = (α t).val := by
  let u := fun t : I × I => γ t.1
  obtain ⟨H,h₀,h⟩ := D.advance u (γ.continuous.comp continuous_fst)
  let w := fun t : I × I => H (t,(α t.2).val)
  have hw : Continuous w := H.continuous.comp (continuous_id.prodMk
    ((continuous_subtype_val.comp α.continuous).comp continuous_snd))
  have hu (s t : I) : w (s,t) ∈ punctured (D.X (γ s)).P := by
    apply (h (s,t)).2
    change (α t).val ∈ punctured (D.X (γ 0)).P
    rw [γ.source]
    exact (α t).property
  have he (s t : I) (ht : α t = (D.X x).w) : w (s,t) = (D.X (γ s)).w.val := by
    have hh := (h (s,t)).1
    change H ((s,t),(D.X (γ 0)).w.val) = _ at hh
    rw [γ.source,← ht] at hh
    exact hh
  let a : ∀ s, D.Loop (γ s) := fun s => {
    toFun := fun t => ⟨w (s,t),hu s t⟩
    continuous_toFun := (hw.comp (continuous_const.prodMk continuous_id)).subtype_mk (hu s)
    source' := Subtype.ext (he s 0 α.source)
    target' := Subtype.ext (he s 1 α.target) }
  exact ⟨a,hw,fun t => h₀ t _⟩

theorem moving_loops (γ : Path x x) (α : D.Loop x) : ∃ a : ∀ s : I, D.Loop (γ s),
    Continuous (fun p : I × I => (a p.1 p.2).val) ∧ ∀ t, (a 0 t).val = (α t).val :=
  D.along_path γ α

end Family

end
end ZilberPink.Energy.Characters
