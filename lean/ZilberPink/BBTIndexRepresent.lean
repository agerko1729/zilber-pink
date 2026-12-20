import ZilberPink.BBTIndexLocalized
import ZilberPink.BBTIndexInterpolant

/-!
# Local analytic recovery from scalar coordinates
-/

namespace ZilberPink.RiemannCover.LineProjection

open Set Filter Function Coordinates PathCover
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω) {m : ℕ}

def pos (F : Fin m → Ω → ℂ) (x : Ω) : Vec (m+1) := Fin.cons (B.j x) (fun i => F i x)

theorem continuous_pos {F : Fin m → Ω → ℂ} (h : ∀ i, B.Controlled (F i)) :
    Continuous (B.pos F) := by
  apply continuous_pi
  exact Fin.cases B.proper.continuous (fun i => (h i).continuous)

def Represents (F : Fin m → Ω → ℂ) (v : Ω → ℂ) (x : Ω) : Prop :=
  ∃ g : Vec (m+1) → ℂ, AnalyticAt ℂ g (B.pos F x) ∧ v =ᶠ[𝓝 x] g ∘ B.pos F

variable {B} {x : Ω} {v f : Ω → ℂ}

theorem Germ.represents (h : B.Germ v x) (F : Fin m → Ω → ℂ) : B.Represents F v x := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨fun u => g (u 0),hg.comp_of_eq (analyticAt_pi_iff.mp analyticAt_id 0) rfl,he⟩

theorem Admissible.exists_lift [T2Space Ω] (h : B.Admissible v x) (hx : B.j x ∈ B.P)
    (hf : B.Controlled f) {s : punctured B.P} (hi : Injective (f ∘ Subtype.val ∘ B.sheets.list s)) :
    ∃ H : Ω → ℂ, B.Controlled H ∧ H x = v x ∧ (∀ y, B.j y = B.j x → y ≠ x → H y = 0) ∧
      ∀ (m : ℕ) (F : Fin m → Ω → ℂ), H ∈ range F → f ∈ range F → B.Represents F v x := by
  obtain ⟨w,hw,hx',hn⟩ := h.localize
  obtain ⟨H,hH,he,g,hg,he'⟩ := hw.interpolant hx hf hi
  refine ⟨H,hH,(he x rfl).trans hx'.self_of_nhds,fun y hy hy' => (he y hy).trans (hn y hy hy'),?_⟩
  rintro n F ⟨j,hj⟩ ⟨k,hk⟩
  let G : Vec (n+1) → ℂ := fun u => u j.succ + ∑ i, (u k.succ)^i.val * g i (u 0)
  have ha (i : Fin (n+1)) : AnalyticAt ℂ (fun u : Vec (n+1) => u i) (B.pos F x) :=
    analyticAt_pi_iff.mp analyticAt_id i
  refine ⟨G,(ha j.succ).add (Finset.analyticAt_fun_sum _ fun i _ =>
    ((ha k.succ).pow _).mul ((hg i).comp_of_eq (ha 0) rfl)),?_⟩
  filter_upwards [hx',(B.proper.continuous.tendsto x).eventually he'] with y hy hh
  change _ = F j y + ∑ i, F k y ^ i.val * g i (B.j y)
  rw [hj,hk,← hy]
  exact hh y rfl

end
end ZilberPink.RiemannCover.LineProjection
