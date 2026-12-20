import ZilberPink.InfinitesimalTangentFrame

/-!
# Algebraic relations on the image of an entire local level set
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q} {a : Vec n}
    {Y : Type}
    {M : Vec n → Y}

open Separation Separation.Curve

/-- Common zero set of the arithmetic relations on the projected level germ. -/
def levelClosure (M : Vec n → Y) (f : Vec n → Vec q) (a : Vec n) : Set (Vec q) :=
  {z | ∀ p : MvPolynomial (Fin q) ℂ, (∀ j, IsAlgebraic ℚ (p.coeff j)) →
    (∀ᶠ t in 𝓝 a, M t = M a → p.eval (f t) = 0) → p.eval z = 0}

variable {s : Fin k → Fin h} {b : Vec k → Vec n}

theorem FramedSlice.closure_eq (H : FramedSlice C M a s b) (hc : ContinuousAt C.g a) :
    algebraicGermClosure (f ∘ b) = levelClosure M f a := by
  have ht : Tendsto b (𝓝 0) (𝓝 a) := H.2.1 ▸ H.1.continuousAt.tendsto
  let w := fun t => select s (C.g t) - select s (C.g a)
  have hw : Tendsto w (𝓝 a) (𝓝 0) := by
    have h : ContinuousAt w a := ((select s).continuous.continuousAt.comp hc).sub continuousAt_const
    simpa only [w,sub_self] using h.tendsto
  apply Set.Subset.antisymm
  · intro z hz p hp he
    refine hz p hp ?_
    filter_upwards [ht.eventually he,H.2.2.1] with t ht he
    exact ht he
  intro z hz p hp he
  refine hz p hp ?_
  filter_upwards [hw.eventually he,H.2.2.2.1] with t ht he h
  change p.eval (f (b (select s (C.g t) - select s (C.g a)))) = 0 at ht
  rwa [he h] at ht

/-- An arithmetic point must lie on the level in question. The
lower bound refers to the full projected level germ at that point. -/
theorem FramedSlice.separated (H : FramedSlice C M a s b) (hc : AnalyticAt ℂ C.g a)
    (ha : ∀ i, IsAlgebraic ℚ (C.g a i))
    (hf : ∀ i, RegularOverAlgebraics (C.g ∘ b) (fun t => f (b t) i)) :
    ∃ᶠ t in 𝓝 a, M t = M a ∧ SeparatedOn (levelClosure M f a) (f t) := by
  have ht : Tendsto b (𝓝 0) (𝓝 a) := H.2.1 ▸ H.1.continuousAt.tendsto
  have hx : ∀ i, IsAlgebraic ℚ ((C.g ∘ b) 0 i) := by simpa only [Function.comp_apply,H.2.1] using ha
  intro hn
  obtain ⟨t,⟨ht,he⟩,hs⟩ := H.2.2.2.2.exists_separatedOn_closure (F := f ∘ b)
    (hc.comp_of_eq H.1 H.2.1) hx hf ((ht.eventually hn).and H.2.2.1)
  rw [H.closure_eq hc.continuousAt] at hs
  exact ht ⟨he,hs⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
