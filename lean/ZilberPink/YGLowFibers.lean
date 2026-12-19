import ZilberPink.YGCount
import ZilberPink.Energy.Words

/-!
# Counting low-energy branches by reduced characters

One can label the points of each fiber by the sheets
of a finite cover, using a different labeling in each
fiber. Equal labels imply congruent characters.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set

variable {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ} {B : Set ℂ}
  {d : ℕ} {K : ℝ}

def lowFiber (A : PlaneAtlas Ω) (e : Ω → ℝ) (K : ℝ) (z : ℂ) : Set Ω :=
  {x | A.proj x = z ∧ e x ≤ K}

def LowFibers (A : PlaneAtlas Ω) (e : Ω → ℝ) (B : Set ℂ) (K : ℝ) (d : ℕ) : Prop :=
  ∀ z ∈ B, (A.lowFiber e K z).Finite ∧ (A.lowFiber e K z).ncard ≤ d

theorem LowFibers.count (h : A.LowFibers e B K d) {S : Set Ω} (hs : MapsTo A.proj S B) (he : ∀ x ∈ S, e x ≤ K) :
    ∀ z, (A.fiber S z).ncard ≤ d := by
  intro z
  by_cases hz : z ∈ B
  · have hh : A.fiber S z ⊆ A.lowFiber e K z := fun x hx => ⟨hx.2,he x hx.1⟩
    exact (ncard_le_ncard hh (h z hz).1).trans (h z hz).2
  · have ht : z ∉ A.proj '' S := fun hh => hz (hs.image_subset hh)
    simp [fiber_eq_empty ht]

omit [TopologicalSpace Ω] in
theorem count_of_traces {F : Type*} [Group F] {r m : ℕ} {X : Set Ω} {S : Set F}
    (hgen : Submonoid.closure S = ⊤)
    (label : X → Fin d) (rep : X → F →* Matrix (Fin r) (Fin r) ℂ) (tr : X → F → ℤ)
    (htr : ∀ x g, Matrix.trace (rep x g) = (tr x g : ℂ))
    (hi : ∀ x y, label x = label y → tr x = tr y → x = y)
    (hm : ∀ x y, label x = label y → ∀ g, Int.ModEq (2^m) (tr x g) (tr y g))
    (hs : ∀ x (w : List F), (∀ t ∈ w, t ∈ S) → w.length ≤ 2*r^2 →
      Real.log (1+|(tr x w.prod:ℝ)|) < ((m:ℝ)-1)*Real.log 2) :
    X.Finite ∧ X.ncard ≤ d := by
  have hinj : Function.Injective label := by
    intro x y hxy
    apply hi x y hxy
    exact trace_eq_of_small_congruent (rep x) (rep y) hgen (tr x) (tr y) (htr x) (htr y) (hm x y hxy)
      (fun w hw hl => ⟨hs x w hw hl,hs y w hw hl⟩)
  letI := Finite.of_injective label hinj
  exact ⟨Set.toFinite X,by simpa using Nat.card_le_card_of_injective label hinj⟩

theorem count_lowFiber_of_traces {F : Type*} [Group F] {r m : ℕ} {z : ℂ} {S : Set F} {C h T : ℝ}
    (hgen : Submonoid.closure S = ⊤)
    (label : A.lowFiber e (2*K) z → Fin d)
    (rep : A.lowFiber e (2*K) z → F →* Matrix (Fin r) (Fin r) ℂ)
    (tr : A.lowFiber e (2*K) z → F → ℤ)
    (htr : ∀ x g, Matrix.trace (rep x g) = (tr x g : ℂ))
    (hi : ∀ x y, label x = label y → tr x = tr y → x = y)
    (hm : ∀ x y, label x = label y → ∀ g, Int.ModEq (2^m) (tr x g) (tr y g))
    (hC : 0 ≤ C) (hh : 1 ≤ h) (hT : 1 ≤ T) (hK : 1 ≤ K) (hp : traceMultiplier C * h * T * Real.sqrt K < m)
    (hs : ∀ x (w : List F), (∀ t ∈ w, t ∈ S) → w.length ≤ 2*r^2 →
      Real.log (1+|(tr x w.prod:ℝ)|) ≤ C*h*(1+4*T)*(1+Real.sqrt (e x.val))) :
    (A.lowFiber e (2*K) z).Finite ∧ (A.lowFiber e (2*K) z).ncard ≤ d := by
  refine count_of_traces hgen label rep tr htr hi hm fun x w hw hl => ?_
  have hx := x.property.2
  calc
    _ ≤ _ := hs x w hw hl
    _ ≤ C*h*(1+4*T)*(1+Real.sqrt (2*K)) := by gcongr
    _ < _ := trace_threshold hC hh hT hK hp

end ZilberPink.Energy.PlaneAtlas
