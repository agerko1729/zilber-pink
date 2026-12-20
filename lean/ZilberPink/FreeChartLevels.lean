import ZilberPink.InfinitesimalSeparation
import ZilberPink.FreeChartArithmetic

/-!
# Separation under a change of auxiliary coordinates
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
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {M : Vec n → Y}

open Separation FreeCoordinates
variable {I : Finset (Fin h)} {b : Vec n}

/-- An inclusion of projected level germs, witnessed in the source. -/
def LevelMap (M : Vec n → Y) (f : Vec n → Vec q) (a b : Vec n) :=
  ∃ L : Vec n → Vec n, Tendsto L (𝓝 a) (𝓝 b) ∧
    ∀ᶠ t in 𝓝 a, M t = M a → M (L t) = M b ∧ f (L t) = f t

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem LevelMap.subset (h : LevelMap M f a b) : levelClosure M f a ⊆ levelClosure M f b := by
  obtain ⟨L,hL,ht⟩ := h
  intro y hy p hp he
  apply hy p hp
  filter_upwards [ht,hL.eventually he] with t ht he hm
  rw [← (ht hm).2]
  exact he (ht hm).1

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem LevelMap.separated (h : LevelMap M f a b) (h' : LevelMap M f b a)
    (hs : ∃ᶠ t in 𝓝 a, M t = M a ∧ SeparatedOn (levelClosure M f a) (f t)) :
    ∃ᶠ t in 𝓝 b, M t = M b ∧ SeparatedOn (levelClosure M f b) (f t) := by
  rw [Set.Subset.antisymm h.subset h'.subset] at hs
  obtain ⟨L,hL,ht⟩ := h
  intro hn
  obtain ⟨t,⟨he,hs⟩,ht,hn⟩ := (hs.and_eventually (ht.and (hL.eventually hn))).exists
  exact hn ⟨(ht he).1,(ht he).2.symm ▸ hs⟩

/-- When the projected level germ is unchanged by varying designated
coordinates, they need not be algebraic at the starting point. -/
theorem ArithmeticLeaves.off (H : ArithmeticLeaves C M) (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i))
    {U : Set (Vec n)} (hU : U ∈ 𝓝 0)
    (h : ∀ a ∈ U, ∀ b ∈ U, Same I (C.g a) (C.g b) → LevelMap M f a b) :
    ∀ᶠ a in 𝓝 0, (∀ i, i ∉ I → IsAlgebraic ℚ (C.g a i)) →
      ∃ᶠ t in 𝓝 a, M t = M a ∧ SeparatedOn (levelClosure M f a) (f t) := by
  have hu : ∀ᶠ t in 𝓝 0, t ∈ U := hU
  filter_upwards [good C,eventually_eventually_nhds.mpr (hu.and (H _ _ hf).2)] with a ha hh hx
  obtain ⟨b,⟨hb,he⟩,hu,hsep⟩ := ((ha.approx hx).and_eventually hh).exists
  have hv := hh.self_of_nhds.1
  exact (h b hu a hv he.symm).separated (h a hv b hu he) (hsep hb)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
